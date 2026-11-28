"""Secure Portal v1.1: local authentication with hardened storage and recovery."""

from __future__ import annotations

from contextlib import closing
import hashlib
import hmac
import json
import os
import queue
import random
import re
import secrets
import sqlite3
import subprocess
import sys
import threading
import time
import tkinter as tk
from tkinter import messagebox
from pathlib import Path
from typing import Callable, Optional, TypeVar

import customtkinter as ctk

APP_DIR = Path(__file__).resolve().parent


def _default_data_dir() -> Path:
    """Return a per-user writable data directory (not the install directory)."""
    if os.name == "nt":
        base = os.environ.get("LOCALAPPDATA")
        return (Path(base) if base else Path.home() / "AppData" / "Local") / "SecurePortal"
    base = os.environ.get("XDG_DATA_HOME")
    return (Path(base) / "secure-portal") if base else Path.home() / ".local" / "share" / "secure-portal"


DATA_DIR = _default_data_dir()
DB_PATH = DATA_DIR / "users.db"
SESSION_PATH = DATA_DIR / "session.json"
LEGACY_DB_PATH = APP_DIR / "users.db"
LEGACY_SESSION_PATH = APP_DIR / "session.json"

WINDOW_WIDTH = 460
WINDOW_HEIGHT = 630

# Existing installations used 200,000 PBKDF2 iterations. Those hashes remain
# verifiable and are upgraded after the next successful sign-in.
LEGACY_PBKDF2_ITERATIONS = 200_000
PBKDF2_ITERATIONS = 600_000
PASSWORD_MIN_LENGTH = 15
PASSWORD_MAX_LENGTH = 256
MAX_FAILED_ATTEMPTS = 5
LOCKOUT_SECONDS = 30
USERNAME_PATTERN = re.compile(r"^[A-Za-z0-9_-]{3,30}$")
EMAIL_PATTERN = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
RECOVERY_CODE_COUNT = 10
RECOVERY_CODE_LENGTH = 20
RECOVERY_CODE_ALPHABET = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
COMMON_PASSWORDS = frozenset({
    "password", "password123", "password123456", "123456789012345",
    "qwertyuiopasdfg", "letmein123456789", "welcome1234567",
    "admin123456789", "iloveyou1234567", "changeme123456",
})

try:
    from argon2 import PasswordHasher
    from argon2.exceptions import InvalidHashError, VerificationError, VerifyMismatchError

    _ARGON2_HASHER = PasswordHasher(
        time_cost=2,
        memory_cost=19_456,
        parallelism=1,
        hash_len=32,
        salt_len=16,
    )
except ImportError:  # PBKDF2 remains available when argon2-cffi is not installed.
    PasswordHasher = None  # type: ignore[assignment,misc]
    InvalidHashError = VerificationError = VerifyMismatchError = Exception
    _ARGON2_HASHER = None

T = TypeVar("T")


def validate_password(password: str) -> Optional[str]:
    """Validate password length and reject a small set of very common choices."""
    if len(password) < PASSWORD_MIN_LENGTH:
        return f"Password must be at least {PASSWORD_MIN_LENGTH} characters long."
    if len(password) > PASSWORD_MAX_LENGTH:
        return f"Password must not exceed {PASSWORD_MAX_LENGTH} characters."
    if password.casefold() in COMMON_PASSWORDS:
        return "Choose a less common password or passphrase."
    return None


def hash_password(password: str, salt: Optional[bytes] = None) -> str:
    """Hash a password with Argon2id, or PBKDF2-HMAC-SHA256 as a fallback."""
    if _ARGON2_HASHER is not None:
        return _ARGON2_HASHER.hash(password, salt=salt) if salt is not None else _ARGON2_HASHER.hash(password)

    actual_salt = salt or os.urandom(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), actual_salt, PBKDF2_ITERATIONS
    )
    return f"pbkdf2_sha256${PBKDF2_ITERATIONS}${actual_salt.hex()}${digest.hex()}"


def verify_password(password: str, stored_hash: str) -> bool:
    """Verify Argon2id, versioned PBKDF2, and the application's original hash format."""
    if stored_hash.startswith("$argon2"):
        if _ARGON2_HASHER is None:
            return False
        try:
            return bool(_ARGON2_HASHER.verify(stored_hash, password))
        except (VerifyMismatchError, VerificationError, InvalidHashError, ValueError, TypeError):
            return False

    try:
        if stored_hash.startswith("pbkdf2_sha256$"):
            scheme, iterations_text, salt_hex, digest_hex = stored_hash.split("$", 3)
            if scheme != "pbkdf2_sha256":
                return False
            iterations = int(iterations_text)
            if not 1 <= iterations <= 2_000_000:
                return False
        else:
            # Backward compatibility with the original unversioned salt:digest format.
            salt_hex, digest_hex = stored_hash.split(":", 1)
            iterations = LEGACY_PBKDF2_ITERATIONS
        salt = bytes.fromhex(salt_hex)
        expected = bytes.fromhex(digest_hex)
    except (ValueError, TypeError):
        return False

    actual = hashlib.pbkdf2_hmac(
        "sha256", password.encode("utf-8"), salt, iterations
    )
    return hmac.compare_digest(actual, expected)


def password_hash_needs_upgrade(stored_hash: str) -> bool:
    """Return True when a valid old hash should be re-encoded with current settings."""
    if _ARGON2_HASHER is not None:
        if not stored_hash.startswith("$argon2"):
            return True
        try:
            return _ARGON2_HASHER.check_needs_rehash(stored_hash)
        except (InvalidHashError, ValueError, TypeError):
            return True

    if not stored_hash.startswith("pbkdf2_sha256$"):
        return True
    try:
        scheme, iterations_text, _salt_hex, _digest_hex = stored_hash.split("$", 3)
        return scheme != "pbkdf2_sha256" or int(iterations_text) < PBKDF2_ITERATIONS
    except (ValueError, TypeError):
        return True


def evaluate_password_strength(password: str) -> tuple[str, str, float]:
    """Provide a simple length-led estimate; character mix is not mandatory."""
    if not password:
        return ("", "gray", 0.0)
    if password.casefold() in COMMON_PASSWORDS or len(password) < 12:
        return ("Weak", "#ef4444", 0.2)
    if len(password) < PASSWORD_MIN_LENGTH:
        return ("Fair", "#f59e0b", 0.45)
    if len(password) < 20:
        return ("Good", "#3b82f6", 0.75)
    return ("Strong", "#22c55e", 1.0)


class AuthManager:
    """SQLite authentication, lockouts, recovery codes, and account management."""

    def __init__(self, db_path: Path = DB_PATH) -> None:
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._migrate_legacy_database_if_needed()
        # A dummy hash makes unknown usernames take roughly the same verification path.
        self._dummy_password_hash = hash_password(secrets.token_urlsafe(32))
        self._init_db()

    def _migrate_legacy_database_if_needed(self) -> None:
        """Copy an existing install-folder database into the per-user data directory."""
        try:
            is_default_db = self.db_path.resolve() == DB_PATH.resolve()
            same_file = LEGACY_DB_PATH.resolve() == self.db_path.resolve()
        except OSError:
            is_default_db = same_file = False
        if not is_default_db or same_file or self.db_path.exists() or not LEGACY_DB_PATH.exists():
            return

        migration_path = self.db_path.with_suffix(self.db_path.suffix + ".migrating")
        if migration_path.exists():
            migration_path.unlink()
        source = sqlite3.connect(LEGACY_DB_PATH, timeout=10)
        target = sqlite3.connect(migration_path, timeout=10)
        try:
            source.backup(target)
            target.commit()
            target.close()
            target = None
            os.replace(migration_path, self.db_path)
        except Exception:
            if target is not None:
                target.close()
                target = None
            if migration_path.exists():
                migration_path.unlink()
            raise
        finally:
            if target is not None:
                target.close()
            source.close()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.db_path, timeout=10.0)
        conn.execute("PRAGMA foreign_keys = ON")
        conn.execute("PRAGMA busy_timeout = 10000")
        return conn

    @staticmethod
    def _migrate_login_history_foreign_key(conn: sqlite3.Connection) -> None:
        """Rebuild older login_history tables while preserving their records."""
        conn.commit()
        conn.execute("PRAGMA foreign_keys = OFF")
        try:
            conn.execute("BEGIN IMMEDIATE")
            conn.execute(
                """
                CREATE TABLE login_history_new (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER,
                    username TEXT NOT NULL,
                    status TEXT NOT NULL,
                    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                    FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
                )
                """
            )
            conn.execute(
                """
                INSERT INTO login_history_new (id, user_id, username, status, created_at)
                SELECT h.id,
                       CASE WHEN h.user_id IS NULL OR u.id IS NOT NULL THEN h.user_id ELSE NULL END,
                       h.username, h.status, h.created_at
                FROM login_history AS h
                LEFT JOIN users AS u ON u.id = h.user_id
                """
            )
            conn.execute("DROP TABLE login_history")
            conn.execute("ALTER TABLE login_history_new RENAME TO login_history")
            conn.commit()
        except Exception:
            conn.rollback()
            raise
        finally:
            conn.execute("PRAGMA foreign_keys = ON")

    def _init_db(self) -> None:
        with closing(self._connect()) as conn:
            conn.execute("PRAGMA journal_mode = WAL")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS users (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    username TEXT NOT NULL UNIQUE COLLATE NOCASE,
                    email TEXT NOT NULL DEFAULT '',
                    password_hash TEXT NOT NULL,
                    failed_attempts INTEGER NOT NULL DEFAULT 0,
                    locked_until REAL NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
                )
                """
            )
            existing_cols = {
                row[1] for row in conn.execute("PRAGMA table_info(users)").fetchall()
            }
            migrations = {
                "email": "ALTER TABLE users ADD COLUMN email TEXT NOT NULL DEFAULT ''",
                "failed_attempts": "ALTER TABLE users ADD COLUMN failed_attempts INTEGER NOT NULL DEFAULT 0",
                "locked_until": "ALTER TABLE users ADD COLUMN locked_until REAL NOT NULL DEFAULT 0",
            }
            for col, ddl in migrations.items():
                if col not in existing_cols:
                    conn.execute(ddl)

            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS login_history (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER,
                    username TEXT NOT NULL,
                    status TEXT NOT NULL,
                    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                    FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
                )
                """
            )
            history_sql_row = conn.execute(
                "SELECT sql FROM sqlite_master WHERE type='table' AND name='login_history'"
            ).fetchone()
            history_sql = (history_sql_row[0] or "") if history_sql_row else ""
            if "FOREIGN KEY" not in history_sql.upper():
                self._migrate_login_history_foreign_key(conn)

            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS unknown_login_attempts (
                    username TEXT PRIMARY KEY COLLATE NOCASE,
                    failed_attempts INTEGER NOT NULL DEFAULT 0,
                    locked_until REAL NOT NULL DEFAULT 0
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS recovery_codes (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    user_id INTEGER NOT NULL,
                    code_hash TEXT NOT NULL UNIQUE,
                    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP,
                    used_at TEXT,
                    FOREIGN KEY(user_id) REFERENCES users(id) ON DELETE CASCADE
                )
                """
            )
            conn.execute(
                "CREATE INDEX IF NOT EXISTS idx_login_history_user_id_id "
                "ON login_history(user_id, id DESC)"
            )
            conn.execute(
                "CREATE INDEX IF NOT EXISTS idx_recovery_codes_user_unused "
                "ON recovery_codes(user_id, used_at)"
            )
            conn.execute("PRAGMA user_version = 2")
            conn.commit()

    def _record_login_event(
        self, conn: sqlite3.Connection, user_id: Optional[int], username: str, status: str
    ) -> None:
        conn.execute(
            "INSERT INTO login_history (user_id, username, status) VALUES (?, ?, ?)",
            (user_id, username, status),
        )

    def register(self, username: str, email: str, password: str) -> tuple[bool, str]:
        """Validate and create a new local account."""
        username = username.strip()
        email = email.strip().lower()
        if not USERNAME_PATTERN.fullmatch(username):
            return False, "Username must be 3-30 characters (letters, numbers, _ or -)."
        if not EMAIL_PATTERN.fullmatch(email):
            return False, "Please enter a valid email address."
        password_error = validate_password(password)
        if password_error is not None:
            return False, password_error

        password_hash = hash_password(password)
        try:
            with closing(self._connect()) as conn:
                conn.execute(
                    "INSERT INTO users (username, email, password_hash) VALUES (?, ?, ?)",
                    (username, email, password_hash),
                )
                conn.commit()
        except sqlite3.IntegrityError:
            return False, "That username is already taken."
        return True, "Account created! You can now sign in."

    def authenticate(
        self, username: str, password: str
    ) -> tuple[bool, Optional[dict], int, Optional[int]]:
        """Verify credentials; return (success, user, lockout seconds, attempts left)."""
        username = username.strip()
        if not username or not password:
            return False, None, 0, None
        if not USERNAME_PATTERN.fullmatch(username) or len(password) > PASSWORD_MAX_LENGTH:
            verify_password(password[:PASSWORD_MAX_LENGTH], self._dummy_password_hash)
            return False, None, 0, None

        now = time.time()
        with closing(self._connect()) as conn:
            row = conn.execute(
                """
                SELECT id, username, email, password_hash, failed_attempts, locked_until, created_at
                FROM users WHERE username = ?
                """,
                (username,),
            ).fetchone()

            if row is None:
                verify_password(password, self._dummy_password_hash)
                self._record_login_event(conn, None, username, "failed")
                username_key = username.lower()
                unknown = conn.execute(
                    "SELECT failed_attempts, locked_until FROM unknown_login_attempts WHERE username = ?",
                    (username_key,),
                ).fetchone()
                failed = 0 if unknown is None else unknown[0]
                locked_until = 0 if unknown is None else unknown[1]
                if locked_until > now:
                    remaining = int(locked_until - now) + 1
                    conn.commit()
                    return False, None, remaining, 0

                failed += 1
                if failed >= MAX_FAILED_ATTEMPTS:
                    new_lockout = now + LOCKOUT_SECONDS
                    conn.execute(
                        """
                        INSERT INTO unknown_login_attempts (username, failed_attempts, locked_until)
                        VALUES (?, 0, ?)
                        ON CONFLICT(username) DO UPDATE SET
                            failed_attempts = 0, locked_until = excluded.locked_until
                        """,
                        (username_key, new_lockout),
                    )
                    conn.commit()
                    return False, None, LOCKOUT_SECONDS, 0

                conn.execute(
                    """
                    INSERT INTO unknown_login_attempts (username, failed_attempts, locked_until)
                    VALUES (?, ?, 0)
                    ON CONFLICT(username) DO UPDATE SET
                        failed_attempts = excluded.failed_attempts, locked_until = 0
                    """,
                    (username_key, failed),
                )
                conn.commit()
                return False, None, 0, MAX_FAILED_ATTEMPTS - failed

            user_id, db_user, email, pw_hash, failed, locked_until, created_at = row
            if locked_until > now:
                verify_password(password, self._dummy_password_hash)
                return False, None, int(locked_until - now) + 1, 0

            if verify_password(password, pw_hash):
                last_login_row = conn.execute(
                    """
                    SELECT created_at FROM login_history
                    WHERE user_id = ? AND status = 'success'
                    ORDER BY id DESC LIMIT 1
                    """,
                    (user_id,),
                ).fetchone()
                if password_hash_needs_upgrade(pw_hash):
                    conn.execute(
                        "UPDATE users SET password_hash = ? WHERE id = ?",
                        (hash_password(password), user_id),
                    )
                conn.execute(
                    "UPDATE users SET failed_attempts = 0, locked_until = 0 WHERE id = ?",
                    (user_id,),
                )
                conn.execute(
                    "DELETE FROM unknown_login_attempts WHERE username = ?",
                    (username.lower(),),
                )
                self._record_login_event(conn, user_id, db_user, "success")
                conn.commit()
                return True, {
                    "id": user_id,
                    "username": db_user,
                    "email": email,
                    "created_at": created_at,
                    "last_login": last_login_row[0] if last_login_row else "First sign-in",
                }, 0, MAX_FAILED_ATTEMPTS

            failed += 1
            self._record_login_event(conn, user_id, db_user, "failed")
            if failed >= MAX_FAILED_ATTEMPTS:
                new_lockout = now + LOCKOUT_SECONDS
                conn.execute(
                    "UPDATE users SET failed_attempts = 0, locked_until = ? WHERE id = ?",
                    (new_lockout, user_id),
                )
                conn.commit()
                return False, None, LOCKOUT_SECONDS, 0

            conn.execute(
                "UPDATE users SET failed_attempts = ? WHERE id = ?",
                (failed, user_id),
            )
            conn.commit()
            return False, None, 0, MAX_FAILED_ATTEMPTS - failed

    @staticmethod
    def _normalize_recovery_code(code: str) -> str:
        return "".join(char for char in code.upper() if char in RECOVERY_CODE_ALPHABET)

    @classmethod
    def _recovery_code_hash(cls, code: str) -> str:
        normalized = cls._normalize_recovery_code(code)
        return hashlib.sha256(normalized.encode("ascii", errors="ignore")).hexdigest()

    def generate_recovery_codes(
        self, user_id: int, current_password: str
    ) -> tuple[bool, list[str] | str]:
        """Replace the user's recovery codes and return their plaintext values once."""
        with closing(self._connect()) as conn:
            row = conn.execute(
                "SELECT password_hash FROM users WHERE id = ?", (user_id,)
            ).fetchone()
            if row is None or not verify_password(current_password, row[0]):
                return False, "Current password is incorrect."

            alphabet = RECOVERY_CODE_ALPHABET
            codes = [
                "-".join(
                    "".join(secrets.choice(alphabet) for _ in range(5))
                    for _ in range(4)
                )
                for _ in range(RECOVERY_CODE_COUNT)
            ]
            conn.execute("BEGIN IMMEDIATE")
            conn.execute("DELETE FROM recovery_codes WHERE user_id = ?", (user_id,))
            conn.executemany(
                "INSERT INTO recovery_codes (user_id, code_hash) VALUES (?, ?)",
                [(user_id, self._recovery_code_hash(code)) for code in codes],
            )
            conn.commit()
            return True, codes

    def reset_password_with_recovery_code(
        self, username: str, recovery_code: str, new_password: str
    ) -> tuple[bool, str]:
        """Atomically consume one recovery code and replace the account password."""
        username = username.strip()
        if not USERNAME_PATTERN.fullmatch(username):
            return False, "Username or recovery code is invalid."
        password_error = validate_password(new_password)
        if password_error is not None:
            return False, password_error
        normalized = self._normalize_recovery_code(recovery_code)
        if len(normalized) != RECOVERY_CODE_LENGTH:
            return False, "Username or recovery code is invalid."
        code_hash = self._recovery_code_hash(recovery_code)

        with closing(self._connect()) as conn:
            conn.execute("BEGIN IMMEDIATE")
            row = conn.execute(
                """
                SELECT u.id, rc.id
                FROM users AS u
                JOIN recovery_codes AS rc ON rc.user_id = u.id
                WHERE u.username = ? AND rc.code_hash = ? AND rc.used_at IS NULL
                """,
                (username, code_hash),
            ).fetchone()
            if row is None:
                conn.rollback()
                return False, "Username or recovery code is invalid."
            user_id, recovery_id = row
            # Do the expensive hash only after a valid one-time code has been found.
            new_hash = hash_password(new_password)
            conn.execute(
                "UPDATE users SET password_hash = ?, failed_attempts = 0, locked_until = 0 WHERE id = ?",
                (new_hash, user_id),
            )
            conn.execute(
                "UPDATE recovery_codes SET used_at = CURRENT_TIMESTAMP WHERE id = ? AND used_at IS NULL",
                (recovery_id,),
            )
            conn.execute(
                "DELETE FROM unknown_login_attempts WHERE username = ?", (username.lower(),)
            )
            conn.commit()
        return True, "Password reset successfully. Sign in with your new password."

    def change_password(
        self, user_id: int, current_password: str, new_password: str
    ) -> tuple[bool, str]:
        """Update password for a signed-in user after verifying the current password."""
        password_error = validate_password(new_password)
        if password_error is not None:
            return False, password_error
        with closing(self._connect()) as conn:
            row = conn.execute(
                "SELECT password_hash FROM users WHERE id = ?", (user_id,)
            ).fetchone()
            if row is None or not verify_password(current_password, row[0]):
                return False, "Current password is incorrect."
            conn.execute(
                "UPDATE users SET password_hash = ? WHERE id = ?",
                (hash_password(new_password), user_id),
            )
            conn.commit()
        return True, "Password updated successfully."

    def delete_account(self, user_id: int, current_password: str) -> tuple[bool, str]:
        """Permanently delete an account after password verification."""
        with closing(self._connect()) as conn:
            row = conn.execute(
                "SELECT password_hash FROM users WHERE id = ?", (user_id,)
            ).fetchone()
            if row is None or not verify_password(current_password, row[0]):
                return False, "Password is incorrect."
            conn.execute("DELETE FROM users WHERE id = ?", (user_id,))
            conn.commit()
        return True, "Account deleted."

    def get_recent_history(self, user_id: int, limit: int = 5) -> list[tuple[str, str]]:
        """Return recent login events for a user."""
        safe_limit = max(1, min(int(limit), 100))
        with closing(self._connect()) as conn:
            return conn.execute(
                """
                SELECT status, created_at FROM login_history
                WHERE user_id = ? ORDER BY id DESC LIMIT ?
                """,
                (user_id, safe_limit),
            ).fetchall()


class LoginApp(ctk.CTk):
    """Main CustomTkinter window managing animated Login, Register, and Dashboard views."""

    def __init__(self, auth: Optional[AuthManager] = None) -> None:
        super().__init__()
        self.auth = auth or AuthManager()
        self._unknown_attempts: dict[str, int] = {}
        self._user_lockouts: dict[str, float] = {}
        self.current_user: Optional[dict] = None
        self._slide_job: Optional[str] = None
        self._shake_job: Optional[str] = None
        self._strength_job: Optional[str] = None
        self._bg_job: Optional[str] = None
        self._lockout_job: Optional[str] = None
        self._spinner_job: Optional[str] = None
        self._worker_poll_job: Optional[str] = None
        self._is_authenticating = False
        self._current_strength = 0.0
        self._orbs: list[dict] = []
        self._mouse_offset = (0.0, 0.0)
        self._parallax = [0.0, 0.0]

        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")

        self.title("Secure Portal")
        self.geometry(f"{WINDOW_WIDTH}x{WINDOW_HEIGHT}")
        self.resizable(False, False)
        self.protocol("WM_DELETE_WINDOW", self.destroy)

        self._build_shell()
        self.bind("<Motion>", self._on_mouse_motion)
        self._start_background_animation()
        self._show_login_view(direction=1)

    def _on_mouse_motion(self, event: tk.Event) -> None:
        nx = (event.x_root - self.winfo_rootx()) / WINDOW_WIDTH - 0.5
        ny = (event.y_root - self.winfo_rooty()) / WINDOW_HEIGHT - 0.5
        self._mouse_offset = (max(-0.5, min(0.5, nx)), max(-0.5, min(0.5, ny)))

    def _build_shell(self) -> None:
        self.bg_canvas = tk.Canvas(self, highlightthickness=0, bd=0)
        self.bg_canvas.place(x=0, y=0, relwidth=1, relheight=1)
        self._init_orbs()
        self._sync_canvas_theme()

        top_bar = ctk.CTkFrame(self, fg_color="transparent")
        top_bar.place(relx=0.5, y=24, relwidth=0.88, anchor="center")
        top_bar.grid_columnconfigure(0, weight=1)

        self.theme_switch = ctk.CTkSwitch(
            top_bar,
            text="Dark Mode",
            command=self._toggle_theme,
        )
        self.theme_switch.select()
        self.theme_switch.grid(row=0, column=1, sticky="e")

        self.card_shadow = ctk.CTkFrame(
            self,
            corner_radius=22,
            fg_color=("#cbd5e1", "#070b14"),
            border_width=0,
        )
        self.card_shadow.place(
            relx=0.508, rely=0.54, relwidth=0.88, relheight=0.84, anchor="center"
        )

        self.card = ctk.CTkFrame(
            self,
            corner_radius=20,
            fg_color=("#f8fafc", "#111827"),
            border_width=2,
            border_color=("#ffffff", "#2e3c54"),
        )
        self.card.place(relx=0.5, rely=0.53, relwidth=0.88, relheight=0.84, anchor="center")
        self.card.grid_columnconfigure(0, weight=1)

    def _init_orbs(self) -> None:
        rng = random.Random(42)
        self._orbs = []
        for _ in range(12):
            radius = rng.randint(18, 52)
            self._orbs.append(
                {
                    "x": rng.uniform(0, WINDOW_WIDTH),
                    "y": rng.uniform(0, WINDOW_HEIGHT),
                    "vx": rng.uniform(-0.45, 0.45) or 0.25,
                    "vy": rng.uniform(-0.45, 0.45) or -0.25,
                    "r": radius,
                    "halo": None,
                    "item": None,
                    "spec": None,
                }
            )

    @staticmethod
    def _lerp_hex(c1: str, c2: str, t: float) -> str:
        r1, g1, b1 = int(c1[1:3], 16), int(c1[3:5], 16), int(c1[5:7], 16)
        r2, g2, b2 = int(c2[1:3], 16), int(c2[3:5], 16), int(c2[5:7], 16)
        r = int(r1 + (r2 - r1) * t)
        g = int(g1 + (g2 - g1) * t)
        b = int(b1 + (b2 - b1) * t)
        return f"#{r:02x}{g:02x}{b:02x}"

    def _draw_gradient(self, is_dark: bool) -> None:
        self.bg_canvas.delete("gradient")
        top = "#070b16" if is_dark else "#dbeafe"
        bottom = "#172554" if is_dark else "#f5f3ff"
        bands = 42
        band_h = WINDOW_HEIGHT / bands + 1
        for i in range(bands):
            color = self._lerp_hex(top, bottom, i / (bands - 1))
            y0 = i * (WINDOW_HEIGHT / bands)
            self.bg_canvas.create_rectangle(
                0,
                y0,
                WINDOW_WIDTH,
                y0 + band_h,
                fill=color,
                outline="",
                tags="gradient",
            )
        self.bg_canvas.tag_lower("gradient")

    def _sync_canvas_theme(self) -> None:
        is_dark = ctk.get_appearance_mode().lower() == "dark"
        self._draw_gradient(is_dark)
        orb_palettes = (
            (
                ("#101b36", "#1e3a8a", "#60a5fa"),
                ("#131838", "#312e81", "#818cf8"),
                ("#0f2238", "#155e75", "#38bdf8"),
            )
            if is_dark
            else (
                ("#e0f2fe", "#93c5fd", "#ffffff"),
                ("#e0e7ff", "#a5b4fc", "#ffffff"),
                ("#f3e8ff", "#d8b4fe", "#ffffff"),
            )
        )
        for idx, orb in enumerate(self._orbs):
            halo_c, body_c, spec_c = orb_palettes[idx % len(orb_palettes)]
            r = orb["r"]
            hr = r * 1.2
            sr = r * 0.34
            sx, sy = orb["x"] - r * 0.32, orb["y"] - r * 0.32
            if orb["item"] is None:
                orb["halo"] = self.bg_canvas.create_oval(
                    orb["x"] - hr, orb["y"] - hr, orb["x"] + hr, orb["y"] + hr,
                    fill=halo_c, outline="",
                )
                orb["item"] = self.bg_canvas.create_oval(
                    orb["x"] - r, orb["y"] - r, orb["x"] + r, orb["y"] + r,
                    fill=body_c, outline="",
                )
                orb["spec"] = self.bg_canvas.create_oval(
                    sx - sr, sy - sr, sx + sr, sy + sr,
                    fill=spec_c, outline="",
                )
            else:
                self.bg_canvas.itemconfigure(orb["halo"], fill=halo_c)
                self.bg_canvas.itemconfigure(orb["item"], fill=body_c)
                self.bg_canvas.itemconfigure(orb["spec"], fill=spec_c)

    def _start_background_animation(self) -> None:
        if not self.winfo_exists():
            return
        self._parallax[0] += (self._mouse_offset[0] - self._parallax[0]) * 0.12
        self._parallax[1] += (self._mouse_offset[1] - self._parallax[1]) * 0.12

        for orb in self._orbs:
            orb["x"] += orb["vx"]
            orb["y"] += orb["vy"]
            r = orb["r"]
            if orb["x"] < -r:
                orb["x"] = WINDOW_WIDTH + r
            elif orb["x"] > WINDOW_WIDTH + r:
                orb["x"] = -r
            if orb["y"] < -r:
                orb["y"] = WINDOW_HEIGHT + r
            elif orb["y"] > WINDOW_HEIGHT + r:
                orb["y"] = -r

            depth = (r / 52.0) * 18.0
            px = orb["x"] + self._parallax[0] * depth
            py = orb["y"] + self._parallax[1] * depth
            hr = r * 1.2
            sr = r * 0.34
            sx, sy = px - r * 0.32, py - r * 0.32
            self.bg_canvas.coords(orb["halo"], px - hr, py - hr, px + hr, py + hr)
            self.bg_canvas.coords(orb["item"], px - r, py - r, px + r, py + r)
            self.bg_canvas.coords(orb["spec"], sx - sr, sy - sr, sx + sr, sy + sr)

        if self._slide_job is None and self._shake_job is None and self.card_shadow.winfo_exists():
            self.card_shadow.place_configure(
                relx=0.508 - self._parallax[0] * 0.014,
                rely=0.54 - self._parallax[1] * 0.012,
            )
        self._bg_job = self.after(33, self._start_background_animation)

    def _animate_card_slide(self, direction: int = 1) -> None:
        """Slide the card smoothly into the center using an ease-out cubic curve."""
        if self._slide_job is not None:
            self.after_cancel(self._slide_job)
            self._slide_job = None

        start_x = 0.5 + (0.95 * direction)
        end_x = 0.5
        steps = 16

        def step(frame: int) -> None:
            if not self.winfo_exists():
                return
            t = frame / steps
            eased = 1.0 - (1.0 - t) ** 3
            x = start_x + (end_x - start_x) * eased
            self.card.place_configure(relx=x)
            self.card_shadow.place_configure(relx=x + 0.008)
            if frame < steps:
                self._slide_job = self.after(14, step, frame + 1)
            else:
                self._slide_job = None

        step(0)

    def _animate_error_shake(self) -> None:
        """Shake the card horizontally and briefly flash a red border on error."""
        if self._shake_job is not None:
            self.after_cancel(self._shake_job)
            self._shake_job = None

        self.card.configure(border_color="#ef4444")
        offsets = [0.022, -0.022, 0.016, -0.016, 0.008, -0.008, 0.0]

        def step(idx: int) -> None:
            if not self.winfo_exists():
                return
            x = 0.5 + offsets[idx]
            self.card.place_configure(relx=x)
            self.card_shadow.place_configure(relx=x + 0.008)
            if idx + 1 < len(offsets):
                self._shake_job = self.after(32, step, idx + 1)
            else:
                self.card.configure(border_color=("#ffffff", "#2e3c54"))
                self._shake_job = None

        step(0)

    def _animate_strength_bar(self, target: float) -> None:
        """Smoothly interpolate the password strength progress bar."""
        if self._strength_job is not None:
            self.after_cancel(self._strength_job)
            self._strength_job = None

        def step() -> None:
            if not self.winfo_exists() or not hasattr(self, "strength_bar"):
                return
            if not self.strength_bar.winfo_exists():
                return
            diff = target - self._current_strength
            if abs(diff) < 0.01:
                self._current_strength = target
                self.strength_bar.set(target)
                self._strength_job = None
                return
            self._current_strength += diff * 0.25
            self.strength_bar.set(self._current_strength)
            self._strength_job = self.after(16, step)

        step()

    def destroy(self) -> None:
        for job in (
            self._slide_job,
            self._shake_job,
            self._strength_job,
            self._bg_job,
            self._lockout_job,
            self._spinner_job,
            self._worker_poll_job,
        ):
            if job is not None:
                try:
                    self.after_cancel(job)
                except tk.TclError:
                    pass
        super().destroy()

    def _toggle_theme(self) -> None:
        mode = "dark" if self.theme_switch.get() == 1 else "light"
        ctk.set_appearance_mode(mode)
        self._sync_canvas_theme()

    def _clear_card(self) -> None:
        for attr in ("_lockout_job", "_spinner_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.after_cancel(job)
                except tk.TclError:
                    pass
                setattr(self, attr, None)
        self._is_authenticating = False
        for widget in self.card.winfo_children():
            widget.destroy()

    def _run_in_background(
        self,
        work: Callable[[], T],
        on_done: Callable[[T], None],
        on_error: Optional[Callable[[Exception], None]] = None,
    ) -> None:
        """Run work in a worker; all Tkinter calls stay on the main thread."""
        result_queue: queue.Queue[tuple[bool, object]] = queue.Queue(maxsize=1)

        def runner() -> None:
            try:
                result_queue.put((True, work()))
            except Exception as exc:
                result_queue.put((False, exc))

        threading.Thread(target=runner, daemon=True, name="secure-portal-worker").start()

        def poll_result() -> None:
            if not self.winfo_exists():
                self._worker_poll_job = None
                return
            try:
                succeeded, payload = result_queue.get_nowait()
            except queue.Empty:
                self._worker_poll_job = self.after(30, poll_result)
                return

            self._worker_poll_job = None
            if succeeded:
                on_done(payload)  # type: ignore[arg-type]
            elif on_error is not None:
                on_error(payload if isinstance(payload, Exception) else RuntimeError(str(payload)))
            else:
                messagebox.showerror("Background task failed", str(payload), parent=self)

        self._worker_poll_job = self.after(30, poll_result)

    def _create_glass_entry(
        self,
        parent: ctk.CTkFrame,
        placeholder: str,
        show: str = "",
        height: int = 40,
    ) -> ctk.CTkEntry:
        """Create a frosted-glass entry with luminous focus border glow."""
        default_border = ("#cbd5e1", "#334155")
        focus_border = ("#3b82f6", "#38bdf8")
        entry = ctk.CTkEntry(
            parent,
            placeholder_text=placeholder,
            show=show,
            height=height,
            corner_radius=10,
            fg_color=("#ffffff", "#1e293b"),
            border_width=1,
            border_color=default_border,
        )
        entry.bind("<FocusIn>", lambda _e: entry.configure(border_color=focus_border, border_width=2))
        entry.bind("<FocusOut>", lambda _e: entry.configure(border_color=default_border, border_width=1))
        return entry

    def _create_password_row(
        self, parent: ctk.CTkFrame, placeholder: str, on_key_release=None
    ) -> ctk.CTkEntry:
        """Create a password entry paired with a show/hide toggle button."""
        row = ctk.CTkFrame(parent, fg_color="transparent")
        row.pack(fill="x", padx=28, pady=(0, 12))
        row.grid_columnconfigure(0, weight=1)

        entry = self._create_glass_entry(row, placeholder=placeholder, show="*", height=40)
        entry.grid(row=0, column=0, sticky="ew", padx=(0, 8))
        if on_key_release is not None:
            entry.bind("<KeyRelease>", on_key_release)

        def toggle_visibility() -> None:
            is_hidden = entry.cget("show") == "*"
            entry.configure(show="" if is_hidden else "*")
            toggle_btn.configure(text="Hide" if is_hidden else "Show")

        toggle_btn = ctk.CTkButton(
            row,
            text="Show",
            width=64,
            height=40,
            corner_radius=10,
            fg_color=("#e2e8f0", "#1e293b"),
            hover_color=("#cbd5e1", "#334155"),
            text_color=("#0f172a", "#e2e8f0"),
            border_width=1,
            border_color=("#cbd5e1", "#334155"),
            command=toggle_visibility,
        )
        toggle_btn.grid(row=0, column=1)
        return entry

    def _load_remembered_username(self) -> str:
        path = SESSION_PATH if SESSION_PATH.exists() else LEGACY_SESSION_PATH
        if not path.exists():
            return ""
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            username = str(data.get("remembered_username", "")) if isinstance(data, dict) else ""
            if not USERNAME_PATTERN.fullmatch(username):
                return ""
            if path == LEGACY_SESSION_PATH and path != SESSION_PATH:
                self._save_remembered_username(username)
            return username
        except (OSError, json.JSONDecodeError, TypeError):
            return ""

    def _save_remembered_username(self, username: str) -> None:
        try:
            SESSION_PATH.parent.mkdir(parents=True, exist_ok=True)
            if username and USERNAME_PATTERN.fullmatch(username):
                temp_path = SESSION_PATH.with_suffix(".tmp")
                temp_path.write_text(
                    json.dumps({"remembered_username": username}), encoding="utf-8"
                )
                os.replace(temp_path, SESSION_PATH)
            elif SESSION_PATH.exists():
                SESSION_PATH.unlink()
            if LEGACY_SESSION_PATH.exists() and LEGACY_SESSION_PATH != SESSION_PATH:
                LEGACY_SESSION_PATH.unlink()
        except OSError:
            # Remembering a username is optional; a filesystem issue must not block sign-in.
            pass

    def _show_login_view(
        self, status_msg: str = "", status_color: str = "#22c55e", direction: int = -1
    ) -> None:
        if self._is_authenticating:
            return
        self._clear_card()
        self.unbind("<Return>")

        ctk.CTkLabel(
            self.card,
            text="Welcome Back",
            font=ctk.CTkFont(size=24, weight="bold"),
        ).pack(pady=(32, 4))

        ctk.CTkLabel(
            self.card,
            text="Sign in to your account",
            text_color="gray",
            font=ctk.CTkFont(size=13),
        ).pack(pady=(0, 24))

        self.login_user_entry = self._create_glass_entry(
            self.card, placeholder="Username", height=40
        )
        self.login_user_entry.pack(fill="x", padx=28, pady=(0, 12))

        remembered = self._load_remembered_username()
        if remembered:
            self.login_user_entry.insert(0, remembered)

        self.login_pass_entry = self._create_password_row(self.card, "Password")

        self.remember_var = ctk.BooleanVar(value=bool(remembered))
        options_row = ctk.CTkFrame(self.card, fg_color="transparent")
        options_row.pack(fill="x", padx=28, pady=(0, 12))
        options_row.grid_columnconfigure(0, weight=1)

        ctk.CTkCheckBox(
            options_row, text="Remember username", variable=self.remember_var
        ).grid(row=0, column=0, sticky="w")
        ctk.CTkButton(
            options_row,
            text="Forgot password?",
            width=112,
            height=26,
            fg_color="transparent",
            hover_color=("gray85", "gray25"),
            text_color=("#2563eb", "#60a5fa"),
            command=self._show_forgot_password_view,
        ).grid(row=0, column=1, sticky="e")

        self.login_status = ctk.CTkLabel(
            self.card,
            text=status_msg,
            text_color=status_color,
            wraplength=340,
            font=ctk.CTkFont(size=12),
        )
        self.login_status.pack(pady=(0, 12))

        self.signin_btn = ctk.CTkButton(
            self.card,
            text="Sign In",
            height=42,
            corner_radius=10,
            fg_color=("#2563eb", "#2563eb"),
            hover_color=("#1d4ed8", "#1d4ed8"),
            border_width=1,
            border_color=("#60a5fa", "#60a5fa"),
            font=ctk.CTkFont(size=14, weight="bold"),
            command=self._handle_login,
        )
        self.signin_btn.pack(fill="x", padx=28, pady=(0, 16))

        ctk.CTkButton(
            self.card,
            text="Don't have an account? Create one",
            fg_color="transparent",
            hover_color=("gray85", "gray25"),
            text_color=("#2563eb", "#60a5fa"),
            command=self._show_register_view,
        ).pack(pady=(0, 20))

        self.bind("<Return>", lambda _event: self._handle_login())
        self._animate_card_slide(direction=direction)
        if remembered:
            key = remembered.lower()
            if self._user_lockouts.get(key, 0.0) > time.monotonic():
                self._start_lockout_countdown(key)

    def _start_lockout_countdown(self, username_key: str) -> None:
        """Update the lockout status label every second until cooldown expires."""
        if self._lockout_job is not None:
            self.after_cancel(self._lockout_job)
            self._lockout_job = None

        def tick() -> None:
            if not self.winfo_exists() or not hasattr(self, "login_status"):
                return
            if not self.login_status.winfo_exists():
                return
            remaining = self._user_lockouts.get(username_key, 0.0) - time.monotonic()
            if remaining > 0:
                self.login_status.configure(
                    text=f"Too many failed attempts. Try again in {int(remaining) + 1}s.",
                    text_color="#ef4444",
                )
                self._lockout_job = self.after(1000, tick)
            else:
                self._user_lockouts.pop(username_key, None)
                self._lockout_job = None
                self.login_status.configure(
                    text="Lockout ended. You may try signing in again.",
                    text_color="gray",
                )

        tick()

    def _handle_login(self) -> None:
        if self._is_authenticating:
            return

        username = self.login_user_entry.get().strip()
        password = self.login_pass_entry.get()

        if not username or not password:
            self.login_status.configure(
                text="Please enter both username and password.",
                text_color="#ef4444",
            )
            self._animate_error_shake()
            return

        username_key = username.lower()
        remaining = self._user_lockouts.get(username_key, 0.0) - time.monotonic()
        if remaining > 0:
            self._start_lockout_countdown(username_key)
            self._animate_error_shake()
            return

        self._is_authenticating = True
        self.signin_btn.configure(state="disabled")
        frames = ["Signing in .", "Signing in ..", "Signing in ...", "Signing in ...."]
        auth_result: dict[str, object] = {"done": False, "value": None, "error": None}

        def finish_if_ready() -> None:
            if not self.winfo_exists() or not self.signin_btn.winfo_exists():
                return
            if self._spinner_job is None and auth_result["done"]:
                error = auth_result.get("error")
                if isinstance(error, Exception):
                    self._is_authenticating = False
                    self.signin_btn.configure(state="normal", text="Sign In")
                    if self.login_status.winfo_exists():
                        self.login_status.configure(
                            text=f"Sign-in failed: {error}", text_color="#ef4444"
                        )
                else:
                    self._complete_login(username, auth_result["value"])  # type: ignore[arg-type]

        def on_auth_done(result: tuple[bool, Optional[dict], int, Optional[int]]) -> None:
            auth_result["done"] = True
            auth_result["value"] = result
            finish_if_ready()

        def on_auth_error(exc: Exception) -> None:
            # Let the spinner finish before completing, so login state is handled once.
            auth_result["done"] = True
            auth_result["error"] = exc
            finish_if_ready()

        self._run_in_background(
            lambda: self.auth.authenticate(username, password),
            on_auth_done,
            on_auth_error,
        )

        def spin(step_idx: int) -> None:
            if not self.winfo_exists() or not self.signin_btn.winfo_exists():
                return
            if step_idx < 6 or not auth_result["done"]:
                self.signin_btn.configure(text=frames[step_idx % len(frames)])
                self._spinner_job = self.after(55, spin, step_idx + 1)
            else:
                self._spinner_job = None
                finish_if_ready()

        spin(0)

    def _complete_login(
        self,
        username: str,
        result: tuple[bool, Optional[dict], int, Optional[int]],
    ) -> None:
        self._is_authenticating = False
        ok, user, lockout_remaining, attempts_left = result
        username_key = username.lower()
        if ok and user is not None:
            self._unknown_attempts.pop(username_key, None)
            self._user_lockouts.pop(username_key, None)
            self.current_user = user
            self._save_remembered_username(username if self.remember_var.get() else "")
            self._show_dashboard_view()
            return

        if self.signin_btn.winfo_exists():
            self.signin_btn.configure(state="normal", text="Sign In")

        if lockout_remaining > 0:
            self._user_lockouts[username_key] = time.monotonic() + lockout_remaining
            self._start_lockout_countdown(username_key)
            self._animate_error_shake()
            return

        if attempts_left is not None:
            self.login_status.configure(
                text=f"Invalid username or password ({attempts_left} attempts left).",
                text_color="#ef4444",
            )
            self._animate_error_shake()
            return

        attempts = self._unknown_attempts.get(username_key, 0) + 1
        if attempts >= MAX_FAILED_ATTEMPTS:
            self._unknown_attempts.pop(username_key, None)
            self._user_lockouts[username_key] = time.monotonic() + LOCKOUT_SECONDS
            self._start_lockout_countdown(username_key)
        else:
            self._unknown_attempts[username_key] = attempts
            left = MAX_FAILED_ATTEMPTS - attempts
            self.login_status.configure(
                text=f"Invalid username or password ({left} attempts left).",
                text_color="#ef4444",
            )
        self._animate_error_shake()

    def _show_register_view(self) -> None:
        if self._is_authenticating:
            return
        self._clear_card()
        self.unbind("<Return>")

        ctk.CTkLabel(
            self.card,
            text="Create Account",
            font=ctk.CTkFont(size=24, weight="bold"),
        ).pack(pady=(28, 4))

        ctk.CTkLabel(
            self.card,
            text="Use a memorable passphrase with at least 15 characters",
            text_color="gray",
            font=ctk.CTkFont(size=13),
        ).pack(pady=(0, 20))

        self.reg_user_entry = self._create_glass_entry(
            self.card, placeholder="Username (3-30 chars)", height=38
        )
        self.reg_user_entry.pack(fill="x", padx=28, pady=(0, 10))

        self.reg_email_entry = self._create_glass_entry(
            self.card, placeholder="Email address", height=38
        )
        self.reg_email_entry.pack(fill="x", padx=28, pady=(0, 10))

        self.reg_pass_entry = self._create_password_row(
            self.card, "Password (15+ characters)", on_key_release=self._update_strength
        )

        self.strength_bar = ctk.CTkProgressBar(self.card, height=6)
        self._current_strength = 0.0
        self.strength_bar.set(0)
        self.strength_bar.pack(fill="x", padx=28, pady=(0, 4))

        self.strength_label = ctk.CTkLabel(
            self.card, text="", font=ctk.CTkFont(size=11)
        )
        self.strength_label.pack(anchor="w", padx=28, pady=(0, 8))

        self.reg_confirm_entry = self._create_password_row(
            self.card, "Confirm Password"
        )

        self.reg_status = ctk.CTkLabel(
            self.card, text="", wraplength=340, font=ctk.CTkFont(size=12)
        )
        self.reg_status.pack(pady=(0, 10))

        self.register_btn = ctk.CTkButton(
            self.card,
            text="Create Account",
            height=42,
            corner_radius=10,
            fg_color=("#2563eb", "#2563eb"),
            hover_color=("#1d4ed8", "#1d4ed8"),
            border_width=1,
            border_color=("#60a5fa", "#60a5fa"),
            font=ctk.CTkFont(size=14, weight="bold"),
            command=self._handle_register,
        )
        self.register_btn.pack(fill="x", padx=28, pady=(0, 12))

        ctk.CTkButton(
            self.card,
            text="Already have an account? Sign in",
            fg_color="transparent",
            hover_color=("gray85", "gray25"),
            text_color=("#2563eb", "#60a5fa"),
            command=lambda: self._show_login_view(),
        ).pack(pady=(0, 16))

        self.bind("<Return>", lambda _event: self._handle_register())
        self._animate_card_slide(direction=1)

    def _update_strength(self, _event=None) -> None:
        label, color, progress = evaluate_password_strength(self.reg_pass_entry.get())
        self.strength_bar.configure(progress_color=color)
        self._animate_strength_bar(progress)
        self.strength_label.configure(text=label, text_color=color)

    def _handle_register(self) -> None:
        if self._is_authenticating:
            return

        username = self.reg_user_entry.get().strip()
        email = self.reg_email_entry.get().strip()
        password = self.reg_pass_entry.get()
        confirm = self.reg_confirm_entry.get()

        if password != confirm:
            self.reg_status.configure(
                text="Passwords do not match.", text_color="#ef4444"
            )
            self._animate_error_shake()
            return
        password_error = validate_password(password)
        if password_error is not None:
            self.reg_status.configure(text=password_error, text_color="#ef4444")
            self._animate_error_shake()
            return

        self._is_authenticating = True
        self.register_btn.configure(state="disabled", text="Creating Account...")

        def on_done(result: tuple[bool, str]) -> None:
            self._is_authenticating = False
            ok, message = result
            if ok:
                self._show_login_view(
                    status_msg=message, status_color="#22c55e", direction=-1
                )
            else:
                if self.register_btn.winfo_exists():
                    self.register_btn.configure(state="normal", text="Create Account")
                if self.reg_status.winfo_exists():
                    self.reg_status.configure(text=message, text_color="#ef4444")
                self._animate_error_shake()

        def on_error(exc: Exception) -> None:
            self._is_authenticating = False
            if self.register_btn.winfo_exists():
                self.register_btn.configure(state="normal", text="Create Account")
            if self.reg_status.winfo_exists():
                self.reg_status.configure(
                    text=f"Account creation failed: {exc}",
                    text_color="#ef4444",
                )

        self._run_in_background(
            lambda: self.auth.register(username, email, password),
            on_done,
            on_error,
        )

    def _show_forgot_password_view(self) -> None:
        if self._is_authenticating:
            return
        self._clear_card()
        self.unbind("<Return>")

        ctk.CTkLabel(
            self.card,
            text="Reset Password",
            font=ctk.CTkFont(size=24, weight="bold"),
        ).pack(pady=(28, 4))

        ctk.CTkLabel(
            self.card,
            text="Use one of your saved one-time recovery codes",
            text_color="gray",
            font=ctk.CTkFont(size=13),
        ).pack(pady=(0, 20))

        self.reset_user_entry = self._create_glass_entry(
            self.card, placeholder="Username", height=40
        )
        self.reset_user_entry.pack(fill="x", padx=28, pady=(0, 12))

        self.reset_code_entry = self._create_glass_entry(
            self.card, placeholder="Recovery code", height=40
        )
        self.reset_code_entry.pack(fill="x", padx=28, pady=(0, 12))

        self.reset_pass_entry = self._create_password_row(
            self.card, "New Password (15+ characters)"
        )
        self.reset_confirm_entry = self._create_password_row(
            self.card, "Confirm New Password"
        )

        self.reset_status = ctk.CTkLabel(
            self.card, text="", wraplength=340, font=ctk.CTkFont(size=12)
        )
        self.reset_status.pack(pady=(0, 10))

        self.reset_btn = ctk.CTkButton(
            self.card,
            text="Reset Password",
            height=42,
            corner_radius=10,
            fg_color=("#2563eb", "#2563eb"),
            hover_color=("#1d4ed8", "#1d4ed8"),
            border_width=1,
            border_color=("#60a5fa", "#60a5fa"),
            font=ctk.CTkFont(size=14, weight="bold"),
            command=self._handle_password_reset,
        )
        self.reset_btn.pack(fill="x", padx=28, pady=(0, 12))

        ctk.CTkButton(
            self.card,
            text="Back to Sign In",
            fg_color="transparent",
            hover_color=("gray85", "gray25"),
            text_color=("#2563eb", "#60a5fa"),
            command=lambda: self._show_login_view(direction=-1),
        ).pack(pady=(0, 16))

        self.bind("<Return>", lambda _event: self._handle_password_reset())
        self._animate_card_slide(direction=1)

    def _handle_password_reset(self) -> None:
        if self._is_authenticating:
            return

        username = self.reset_user_entry.get().strip()
        recovery_code = self.reset_code_entry.get().strip()
        new_pw = self.reset_pass_entry.get()
        confirm = self.reset_confirm_entry.get()

        if new_pw != confirm:
            self.reset_status.configure(
                text="Passwords do not match.", text_color="#ef4444"
            )
            self._animate_error_shake()
            return
        password_error = validate_password(new_pw)
        if password_error is not None:
            self.reset_status.configure(text=password_error, text_color="#ef4444")
            self._animate_error_shake()
            return

        self._is_authenticating = True
        self.reset_btn.configure(state="disabled", text="Resetting...")

        def on_done(result: tuple[bool, str]) -> None:
            self._is_authenticating = False
            ok, msg = result
            if ok:
                self._show_login_view(
                    status_msg=msg, status_color="#22c55e", direction=-1
                )
            else:
                if self.reset_btn.winfo_exists():
                    self.reset_btn.configure(state="normal", text="Reset Password")
                if self.reset_status.winfo_exists():
                    self.reset_status.configure(text=msg, text_color="#ef4444")
                self._animate_error_shake()

        def on_error(exc: Exception) -> None:
            self._is_authenticating = False
            if self.reset_btn.winfo_exists():
                self.reset_btn.configure(state="normal", text="Reset Password")
            if self.reset_status.winfo_exists():
                self.reset_status.configure(
                    text=f"Password reset failed: {exc}",
                    text_color="#ef4444",
                )

        self._run_in_background(
            lambda: self.auth.reset_password_with_recovery_code(username, recovery_code, new_pw),
            on_done,
            on_error,
        )

    @staticmethod
    def _avatar_style(username: str) -> tuple[str, str]:
        """Return (initials, hex_color) deterministically from a username."""
        parts = [p for p in re.split(r"[_-]+", username.strip()) if p]
        if len(parts) >= 2:
            initials = (parts[0][0] + parts[1][0]).upper()
        else:
            initials = username.strip()[:2].upper() or "U"
        palette = ["#2563eb", "#7c3aed", "#059669", "#d97706", "#db2777", "#0891b2"]
        color = palette[sum(ord(ch) for ch in username) % len(palette)]
        return initials, color

    def _launch_calculator(self) -> None:
        calc_path = APP_DIR / "calculator.py"
        if calc_path.exists():
            try:
                subprocess.Popen([sys.executable, str(calc_path)], cwd=str(APP_DIR))
            except OSError as exc:
                messagebox.showerror(
                    "Could not open calculator", str(exc), parent=self
                )

    def _show_dashboard_view(self) -> None:
        if self._is_authenticating:
            return
        self._clear_card()
        self.unbind("<Return>")
        user = self.current_user or {"username": "User", "created_at": ""}
        initials, badge_color = self._avatar_style(user["username"])

        avatar_ring = ctk.CTkFrame(
            self.card,
            width=84,
            height=84,
            corner_radius=42,
            fg_color=("#e2e8f0", "#1e293b"),
            border_width=2,
            border_color=("#ffffff", "#38bdf8"),
        )
        avatar_ring.pack(pady=(20, 10))
        avatar_ring.pack_propagate(False)

        avatar = ctk.CTkFrame(
            avatar_ring,
            width=72,
            height=72,
            corner_radius=36,
            fg_color=badge_color,
        )
        avatar.place(relx=0.5, rely=0.5, anchor="center")
        avatar.pack_propagate(False)
        ctk.CTkLabel(
            avatar,
            text=initials,
            text_color="white",
            font=ctk.CTkFont(size=25, weight="bold"),
        ).place(relx=0.5, rely=0.5, anchor="center")

        ctk.CTkLabel(
            self.card,
            text=f"Hello, {user['username']}!",
            font=ctk.CTkFont(size=24, weight="bold"),
        ).pack(pady=(0, 4))

        ctk.CTkLabel(
            self.card,
            text="You are securely signed in.",
            text_color="#22c55e",
            font=ctk.CTkFont(size=14),
        ).pack(pady=(0, 14))

        history_lines = []
        if "id" in user:
            for status, ts in self.auth.get_recent_history(user["id"], limit=3):
                marker = "OK" if status == "success" else "Failed"
                history_lines.append(f"  {marker} - {ts}")

        info_text = (
            f"Account created: {user.get('created_at', '')}\n"
            f"Last sign-in: {user.get('last_login', 'First sign-in')}"
        )
        if history_lines:
            info_text += "\nRecent activity:\n" + "\n".join(history_lines)

        info_box = ctk.CTkFrame(
            self.card,
            corner_radius=12,
            fg_color=("#ffffff", "#172033"),
            border_width=1,
            border_color=("#cbd5e1", "#2b3a55"),
        )
        info_box.pack(fill="x", padx=28, pady=(0, 14))
        ctk.CTkLabel(
            info_box,
            text=info_text,
            font=ctk.CTkFont(size=12),
            text_color=("gray35", "gray70"),
            justify="left",
        ).pack(padx=12, pady=10, anchor="w")

        if (APP_DIR / "calculator.py").exists():
            ctk.CTkButton(
                self.card,
                text="Open Calculator",
                height=38,
                corner_radius=10,
                fg_color=("#2563eb", "#2563eb"),
                hover_color=("#1d4ed8", "#1d4ed8"),
                border_width=1,
                border_color=("#60a5fa", "#60a5fa"),
                command=self._launch_calculator,
            ).pack(fill="x", padx=28, pady=(0, 10))

        ctk.CTkButton(
            self.card,
            text="Account Settings",
            height=38,
            corner_radius=10,
            fg_color=("#e2e8f0", "#1e293b"),
            hover_color=("#cbd5e1", "#334155"),
            text_color=("#0f172a", "#f8fafc"),
            border_width=1,
            border_color=("#cbd5e1", "#334155"),
            command=self._show_settings_view,
        ).pack(fill="x", padx=28, pady=(0, 10))

        ctk.CTkButton(
            self.card,
            text="Sign Out",
            height=40,
            corner_radius=10,
            fg_color="#ef4444",
            hover_color="#dc2626",
            border_width=1,
            border_color="#f87171",
            command=self._handle_logout,
        ).pack(fill="x", padx=28)
        self._animate_card_slide(direction=1)

    def _show_settings_view(self) -> None:
        if self._is_authenticating:
            return
        self._clear_card()
        self.unbind("<Return>")

        ctk.CTkLabel(
            self.card,
            text="Account Settings",
            font=ctk.CTkFont(size=22, weight="bold"),
        ).pack(pady=(24, 14))

        self.cur_pass_entry = self._create_password_row(self.card, "Current Password")
        self.new_pass_entry = self._create_password_row(
            self.card, "New Password (15+ characters)"
        )
        self.confirm_new_entry = self._create_password_row(
            self.card, "Confirm New Password"
        )

        self.settings_status = ctk.CTkLabel(
            self.card, text="", wraplength=340, font=ctk.CTkFont(size=12)
        )
        self.settings_status.pack(pady=(0, 8))

        self.update_pw_btn = ctk.CTkButton(
            self.card,
            text="Update Password",
            height=38,
            corner_radius=10,
            fg_color=("#2563eb", "#2563eb"),
            hover_color=("#1d4ed8", "#1d4ed8"),
            border_width=1,
            border_color=("#60a5fa", "#60a5fa"),
            command=self._handle_change_password,
        )
        self.update_pw_btn.pack(fill="x", padx=28, pady=(0, 8))

        self.recovery_codes_btn = ctk.CTkButton(
            self.card,
            text="Generate / Replace Recovery Codes",
            height=36,
            corner_radius=10,
            fg_color=("#0f766e", "#0f766e"),
            hover_color=("#0d9488", "#0d9488"),
            command=self._handle_generate_recovery_codes,
        )
        self.recovery_codes_btn.pack(fill="x", padx=28, pady=(0, 10))

        self.delete_acct_btn = ctk.CTkButton(
            self.card,
            text="Delete Account (uses Current Password)",
            height=38,
            corner_radius=10,
            fg_color="#ef4444",
            hover_color="#dc2626",
            border_width=1,
            border_color="#f87171",
            command=self._handle_delete_account,
        )
        self.delete_acct_btn.pack(fill="x", padx=28, pady=(0, 12))

        ctk.CTkButton(
            self.card,
            text="Back to Dashboard",
            fg_color="transparent",
            hover_color=("gray85", "gray25"),
            text_color=("#2563eb", "#60a5fa"),
            command=self._show_dashboard_view,
        ).pack()
        self.bind("<Return>", lambda _event: self._handle_change_password())
        self._animate_card_slide(direction=1)

    def _set_settings_buttons_state(self, state: str) -> None:
        if self.update_pw_btn.winfo_exists():
            self.update_pw_btn.configure(state=state)
        if self.delete_acct_btn.winfo_exists():
            self.delete_acct_btn.configure(state=state)
        if self.recovery_codes_btn.winfo_exists():
            self.recovery_codes_btn.configure(state=state)

    def _show_recovery_codes_dialog(self, codes: list[str]) -> None:
        """Display recovery codes once; clipboard access requires an explicit click."""
        dialog = ctk.CTkToplevel(self)
        dialog.title("Your recovery codes")
        dialog.geometry("500x510")
        dialog.resizable(False, False)
        dialog.transient(self)
        dialog.grab_set()

        ctk.CTkLabel(
            dialog,
            text="Save these codes somewhere safe",
            font=ctk.CTkFont(size=20, weight="bold"),
        ).pack(padx=24, pady=(22, 8))
        ctk.CTkLabel(
            dialog,
            text="Each code works once. Replacing this set invalidates all earlier codes.",
            wraplength=440,
            text_color="gray",
            justify="center",
        ).pack(padx=24, pady=(0, 14))

        code_text = "\n".join(codes)
        code_box = ctk.CTkTextbox(dialog, height=280, wrap="none")
        code_box.pack(fill="both", expand=True, padx=24, pady=(0, 12))
        code_box.insert("1.0", code_text)
        code_box.configure(state="disabled")

        copy_status = ctk.CTkLabel(dialog, text="", text_color="#22c55e")
        copy_status.pack(pady=(0, 6))

        def copy_codes() -> None:
            try:
                self.clipboard_clear()
                self.clipboard_append(code_text)
                copy_status.configure(text="Recovery codes copied to clipboard.")
            except tk.TclError:
                copy_status.configure(
                    text="Clipboard unavailable. Copy the codes from this window.",
                    text_color="#ef4444",
                )

        buttons = ctk.CTkFrame(dialog, fg_color="transparent")
        buttons.pack(fill="x", padx=24, pady=(0, 20))
        ctk.CTkButton(
            buttons, text="Copy Codes", command=copy_codes, height=38
        ).pack(side="left", expand=True, fill="x", padx=(0, 6))
        ctk.CTkButton(
            buttons,
            text="Done",
            command=dialog.destroy,
            height=38,
            fg_color=("#475569", "#334155"),
            hover_color=("#334155", "#475569"),
        ).pack(side="left", expand=True, fill="x", padx=(6, 0))

    def _handle_generate_recovery_codes(self) -> None:
        if self.current_user is None or self._is_authenticating:
            return
        current_password = self.cur_pass_entry.get()
        if not current_password:
            self.settings_status.configure(
                text="Enter your current password to generate recovery codes.",
                text_color="#ef4444",
            )
            self._animate_error_shake()
            return

        user_id = self.current_user["id"]
        self._is_authenticating = True
        self._set_settings_buttons_state("disabled")

        def on_done(result: tuple[bool, list[str] | str]) -> None:
            self._is_authenticating = False
            self._set_settings_buttons_state("normal")
            ok, payload = result
            if not ok:
                self.settings_status.configure(text=str(payload), text_color="#ef4444")
                return
            codes = payload if isinstance(payload, list) else []
            self.cur_pass_entry.delete(0, "end")
            self._show_recovery_codes_dialog(codes)
            self.settings_status.configure(
                text="Recovery codes generated. Store them securely; they will not be shown again.",
                text_color="#22c55e",
            )

        def on_error(exc: Exception) -> None:
            self._is_authenticating = False
            self._set_settings_buttons_state("normal")
            self.settings_status.configure(
                text=f"Could not generate recovery codes: {exc}", text_color="#ef4444"
            )

        self._run_in_background(
            lambda: self.auth.generate_recovery_codes(user_id, current_password),
            on_done,
            on_error,
        )

    def _handle_change_password(self) -> None:
        if self.current_user is None or self._is_authenticating:
            return
        cur_pw = self.cur_pass_entry.get()
        new_pw = self.new_pass_entry.get()
        confirm = self.confirm_new_entry.get()

        if new_pw != confirm:
            self.settings_status.configure(
                text="New passwords do not match.", text_color="#ef4444"
            )
            self._animate_error_shake()
            return
        password_error = validate_password(new_pw)
        if password_error is not None:
            self.settings_status.configure(
                text=password_error, text_color="#ef4444"
            )
            self._animate_error_shake()
            return

        user_id = self.current_user["id"]
        self._is_authenticating = True
        self._set_settings_buttons_state("disabled")

        def on_done(result: tuple[bool, str]) -> None:
            self._is_authenticating = False
            self._set_settings_buttons_state("normal")
            ok, msg = result
            if ok:
                if self.settings_status.winfo_exists():
                    self.settings_status.configure(text=msg, text_color="#22c55e")
                self.cur_pass_entry.delete(0, "end")
                self.new_pass_entry.delete(0, "end")
                self.confirm_new_entry.delete(0, "end")
            else:
                if self.settings_status.winfo_exists():
                    self.settings_status.configure(text=msg, text_color="#ef4444")
                self._animate_error_shake()

        def on_error(exc: Exception) -> None:
            self._is_authenticating = False
            self._set_settings_buttons_state("normal")
            if self.settings_status.winfo_exists():
                self.settings_status.configure(
                    text=f"Password update failed: {exc}",
                    text_color="#ef4444",
                )

        self._run_in_background(
            lambda: self.auth.change_password(user_id, cur_pw, new_pw),
            on_done,
            on_error,
        )

    def _handle_delete_account(self) -> None:
        if self.current_user is None or self._is_authenticating:
            return
        cur_pw = self.cur_pass_entry.get()
        if not cur_pw:
            self.settings_status.configure(
                text="Please enter your current password.", text_color="#ef4444"
            )
            self._animate_error_shake()
            return

        confirmed = messagebox.askyesno(
            "Confirm Account Deletion",
            "Are you sure you want to permanently delete your account? This cannot be undone.",
            parent=self,
        )
        if not confirmed:
            return

        user_id = self.current_user["id"]
        self._is_authenticating = True
        self._set_settings_buttons_state("disabled")

        def on_done(result: tuple[bool, str]) -> None:
            self._is_authenticating = False
            ok, msg = result
            if ok:
                self.current_user = None
                self._save_remembered_username("")
                self._show_login_view(
                    status_msg=msg, status_color="gray", direction=-1
                )
            else:
                self._set_settings_buttons_state("normal")
                if self.settings_status.winfo_exists():
                    self.settings_status.configure(text=msg, text_color="#ef4444")
                self._animate_error_shake()

        def on_error(exc: Exception) -> None:
            self._is_authenticating = False
            self._set_settings_buttons_state("normal")
            if self.settings_status.winfo_exists():
                self.settings_status.configure(
                    text=f"Account deletion failed: {exc}",
                    text_color="#ef4444",
                )

        self._run_in_background(
            lambda: self.auth.delete_account(user_id, cur_pw),
            on_done,
            on_error,
        )

    def _handle_logout(self) -> None:
        self.current_user = None
        self._show_login_view(
            status_msg="You have been signed out.", status_color="gray", direction=-1
        )


if __name__ == "__main__":
    app = LoginApp()
    app.mainloop()
 