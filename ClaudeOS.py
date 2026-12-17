#!/usr/bin/env python3
"""
ClaudeOS 0.3 - a tiny desktop OS in ONE Python file (stdlib only).

Run it in PyCharm (right-click -> Run). It opens in its own window.
  python claudeos_v2.py          -> windowed mode (tkinter)
  python claudeos_v2.py --cli    -> plain terminal mode

Highlights
  * Pipes and redirects:  ls | grep txt     echo hi > a.txt     cat a.txt | wc -l
  * Files/text tools:     cp mv rm find grep head tail wc sort uniq tree nano
  * System:               whoami id hostname uname neofetch lscpu free df top ps uptime
  * Fun/useful:           calc cowsay cal python alias export env theme
  * ask <question>        talk to Claude (remembers the conversation; needs the
                          ANTHROPIC_API_KEY environment variable). Try:  cat f.txt | ask summarize
  * Window extras:        Tab completion, Up/Down history, Ctrl+L clear,
                          Ctrl +/- zoom, status bar, `theme dark|matrix|amber|light`,
                          `nano file` opens a real editor window (Ctrl+S saves).

Type 'help' inside ClaudeOS for the full command list.
"""

import ast
import calendar
import contextlib
import difflib
import fnmatch
import getpass
import io
import json
import math
import operator
import os
import platform
import posixpath
import queue
import re
import socket
import subprocess
import sys
import textwrap
import threading
import time
import traceback
import urllib.error
import urllib.request
from collections import deque

try:
    import tkinter as tk
except ImportError:  # no tkinter -> terminal mode only
    tk = None

try:
    import psutil
except ImportError:  # optional
    psutil = None

VERSION = "0.3"
DISK_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "claudeos_disk.json")
BOOT_TIME = time.time()
UI = None  # set to a UIBridge in window mode

# ---------- colors ----------
USE_COLOR = sys.stdout.isatty() or os.environ.get("PYCHARM_HOSTED") == "1"
ANSI = re.compile(r"\x1b\[([0-9;]*)([A-Za-z])")


def c(text, code):
    return f"\033[{code}m{text}\033[0m" if USE_COLOR else text


GREEN, BLUE, CYAN, YELLOW, RED, BOLD = "32", "34", "36", "33", "31", "1"

THEMES = {
    "dark": dict(bg="#0c0c0c", fg="#cccccc", entry="#ffffff",
                 pal={"31": "#ff5f56", "32": "#5af78e", "33": "#f3f99d", "34": "#57c7ff", "36": "#9aedfe"},
                 wall1="#14305a", wall2="#05070d", accent="#4a9eff", panel="#1b1d23", panelfg="#e6e6e6",
                 title="#262a33", titlefg="#e6e6e6", sel="#2d4f7c", field="#12141a", btn="#2a2f3a",
                 iconfg="#ffffff", border="#3a3f4b"),
    "matrix": dict(bg="#000000", fg="#00cc33", entry="#66ff66",
                   pal={"31": "#ff5555", "32": "#33ff66", "33": "#99ff33", "34": "#00cc99", "36": "#66ffcc"},
                   wall1="#003d12", wall2="#000a02", accent="#00e640", panel="#06130a", panelfg="#9cffb0",
                   title="#0b2a12", titlefg="#9cffb0", sel="#0f5a20", field="#030d06", btn="#0f2d16",
                   iconfg="#b6ffc4", border="#14502a"),
    "amber": dict(bg="#120a00", fg="#ffb000", entry="#ffd060",
                  pal={"31": "#ff6a3d", "32": "#ffd24a", "33": "#fff0a0", "34": "#ff9d2e", "36": "#ffc870"},
                  wall1="#4a2500", wall2="#0d0700", accent="#ffa31a", panel="#1a1005", panelfg="#ffd9a0",
                  title="#2e1b08", titlefg="#ffd9a0", sel="#6b4400", field="#120b03", btn="#3a230d",
                  iconfg="#ffe6bd", border="#5a3a14"),
    "light": dict(bg="#fbfbfb", fg="#222222", entry="#000000",
                  pal={"31": "#c62828", "32": "#1b7f3b", "33": "#8a6d00", "34": "#0b57d0", "36": "#00796b"},
                  wall1="#8fbcff", wall2="#eaf2ff", accent="#0b57d0", panel="#f4f4f6", panelfg="#202124",
                  title="#e3e6ec", titlefg="#202124", sel="#b9d4ff", field="#ffffff", btn="#e1e5ec",
                  iconfg="#0b1b33", border="#c4c9d2"),
}


# ---------- per-thread stdout (lets many terminal windows capture output at once) ----------
class ThreadStdout:
    def __init__(self, real):
        self._real = real
        self._local = threading.local()

    def write(self, s):
        t = getattr(self._local, "target", None)
        return (t or self._real).write(s)

    def flush(self):
        if getattr(self._local, "target", None) is None:
            try:
                self._real.flush()
            except Exception:
                pass

    def isatty(self):
        try:
            return self._real.isatty()
        except Exception:
            return False

    def __getattr__(self, name):
        return getattr(self._real, name)


@contextlib.contextmanager
def redirected(target):
    if not isinstance(sys.stdout, ThreadStdout):
        sys.stdout = ThreadStdout(sys.stdout)
    local = sys.stdout._local
    prev = getattr(local, "target", None)
    local.target = target
    try:
        yield
    finally:
        local.target = prev


# ---------- system info (real specs of the machine running it) ----------
def _run(cmd):
    kw = {"capture_output": True, "text": True, "timeout": 6}
    if sys.platform == "win32":
        kw["creationflags"] = 0x08000000  # no flashing console window
    return subprocess.run(cmd, **kw).stdout.strip()


def get_ram():
    """Return (total_mb, used_mb) or (None, None)."""
    try:
        if psutil:
            m = psutil.virtual_memory()
            return m.total // 2**20, (m.total - m.available) // 2**20
        if sys.platform.startswith("linux"):
            info = {}
            with open("/proc/meminfo") as f:
                for line in f:
                    k, v = line.split(":")
                    info[k] = int(v.split()[0])
            return info["MemTotal"] // 1024, (info["MemTotal"] - info["MemAvailable"]) // 1024
        if sys.platform == "win32":
            import ctypes

            class MEM(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                            ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                            ("sullAvailExtendedVirtual", ctypes.c_ulonglong)]
            m = MEM()
            m.dwLength = ctypes.sizeof(MEM)
            ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m))
            return m.ullTotalPhys // 2**20, (m.ullTotalPhys - m.ullAvailPhys) // 2**20
        if sys.platform == "darwin":
            total = int(_run(["sysctl", "-n", "hw.memsize"])) // 2**20
            return total, None
    except Exception:
        pass
    return None, None


_CPU_CACHE = []


def get_cpu_name():
    if _CPU_CACHE:
        return _CPU_CACHE[0]
    name = ""
    try:
        if sys.platform == "win32":
            try:
                out = _run(["powershell", "-NoProfile", "-Command", "(Get-CimInstance Win32_Processor).Name"])
                name = out.splitlines()[0].strip() if out else ""
            except Exception:
                name = ""
            if not name:
                out = _run(["wmic", "cpu", "get", "name"])
                lines = [l.strip() for l in out.splitlines() if l.strip() and l.strip() != "Name"]
                name = lines[0] if lines else ""
        elif sys.platform.startswith("linux"):
            with open("/proc/cpuinfo") as f:
                for line in f:
                    if line.startswith("model name"):
                        name = line.split(":", 1)[1].strip()
                        break
        elif sys.platform == "darwin":
            name = _run(["sysctl", "-n", "machdep.cpu.brand_string"])
    except Exception:
        pass
    name = name or platform.processor() or platform.machine()
    _CPU_CACHE.append(name)
    return name


def disk_usage():
    import shutil
    root = os.path.abspath(os.sep)
    t, u, f = shutil.disk_usage(root)
    return root, t, u, f


def fmt_uptime(sec):
    sec = int(sec)
    h, rem = divmod(sec, 3600)
    m, s = divmod(rem, 60)
    return f"{h}h {m}m {s}s" if h else f"{m}m {s}s"


# ---------- tokenizer (quotes, |, >, >>) ----------
class Op(str):
    """An unquoted shell operator token: | > >>"""


def _tokenize(line, literal=""):
    toks, cur, has, q = [], "", False, None

    def flush():
        nonlocal cur, has
        if cur or has:
            toks.append(cur)
        cur, has = "", False

    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if q:
            if ch == q:
                q = None
            else:
                cur += ch
        elif ch in "'\"" and ch not in literal:
            q, has = ch, True
        elif ch.isspace():
            flush()
        elif ch == "|":
            flush()
            toks.append(Op("|"))
        elif ch == ">":
            flush()
            if line[i + 1:i + 2] == ">":
                toks.append(Op(">>"))
                i += 1
            else:
                toks.append(Op(">"))
        else:
            cur += ch
        i += 1
    if q:
        return toks, q
    flush()
    return toks, None


def tokenize(line):
    lit, toks = "", []
    for _ in range(3):  # an unclosed quote (like in "what's up") is treated as a normal character
        toks, bad = _tokenize(line, lit)
        if not bad:
            return toks
        lit += bad
    return toks


def split_flags(args):
    flags, rest = set(), []
    for x in args:
        if len(x) > 1 and x[0] == "-" and not x[1:].isdigit():
            flags.update(x[1:])
        else:
            rest.append(x)
    return flags, rest


# ---------- safe calculator ----------
_FUNCS = {k: getattr(math, k) for k in ("sqrt", "sin", "cos", "tan", "log", "log10", "exp", "floor",
                                         "ceil", "fabs", "factorial", "radians", "degrees")}
_FUNCS.update(abs=abs, round=round, min=min, max=max)
_CONSTS = {"pi": math.pi, "e": math.e}
_BINOPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv,
           ast.FloorDiv: operator.floordiv, ast.Mod: operator.mod, ast.Pow: operator.pow}


def safe_eval(expr):
    def ev(n):
        if isinstance(n, ast.Expression):
            return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool):
            return n.value
        if isinstance(n, ast.BinOp) and type(n.op) in _BINOPS:
            l, r = ev(n.left), ev(n.right)
            if isinstance(n.op, ast.Pow) and abs(r) > 1000:
                raise ValueError("exponent too large")
            return _BINOPS[type(n.op)](l, r)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.UAdd, ast.USub)):
            v = ev(n.operand)
            return v if isinstance(n.op, ast.UAdd) else -v
        if isinstance(n, ast.Name) and n.id in _CONSTS:
            return _CONSTS[n.id]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _FUNCS and not n.keywords:
            args = [ev(x) for x in n.args]
            if n.func.id == "factorial" and args and args[0] > 1000:
                raise ValueError("number too large")
            return _FUNCS[n.func.id](*args)
        raise ValueError("unsupported expression")
    return ev(ast.parse(expr.strip(), mode="eval"))


# ---------- virtual file system ----------
class VFS:
    def __init__(self, user):
        self.user = user
        self.fs = {}
        self.load()

    def default(self):
        home = f"/home/{self.user}"
        return {
            "/": None, "/home": None, home: None, "/etc": None, "/bin": None,
            "/tmp": None, "/var": None,
            "/etc/os-release": 'NAME="ClaudeOS"\nVERSION="%s"\nID=claudeos\nPRETTY_NAME="ClaudeOS %s"\n' % (VERSION, VERSION),
            "/etc/hostname": "claudeos\n",
            f"{home}/readme.txt": "Welcome to ClaudeOS!\nType 'help' to see commands.\n"
                                  "Try: neofetch, ls | grep read, calc 2^10, ask what is a kernel?\n",
        }

    def load(self):
        try:
            with open(DISK_FILE, "r", encoding="utf-8") as f:
                self.fs = json.load(f)
        except Exception:
            self.fs = self.default()
            self.save()

    def save(self):
        try:
            with open(DISK_FILE, "w", encoding="utf-8") as f:
                json.dump(self.fs, f)
        except OSError:
            pass

    def resolve(self, cwd, path):
        home = f"/home/{self.user}"
        if path == "~" or path.startswith("~/"):
            path = home + path[1:]
        if not path.startswith("/"):
            path = posixpath.join(cwd, path)
        return posixpath.normpath(path)

    def is_dir(self, p):
        return p in self.fs and self.fs[p] is None

    def is_file(self, p):
        return p in self.fs and self.fs[p] is not None

    def children(self, p):
        prefix = "/" if p == "/" else p + "/"
        out = set()
        for k in list(self.fs):
            if k != p and k.startswith(prefix):
                rest = k[len(prefix):]
                if rest and "/" not in rest:
                    out.add(rest)
        return sorted(out)

    def under(self, p):
        """p and everything below it."""
        prefix = "/" if p == "/" else p + "/"
        return sorted(k for k in list(self.fs) if k == p or k.startswith(prefix))


# ---------- Claude integration ----------
def ask_claude(messages):
    """Returns (ok, text)."""
    key = os.environ.get("ANTHROPIC_API_KEY")
    if not key:
        return False, ("No API key found. Set the ANTHROPIC_API_KEY environment variable "
                       "(PyCharm: Run > Edit Configurations > Environment variables).")
    model = os.environ.get("CLAUDEOS_MODEL", "claude-sonnet-5-5")
    body = json.dumps({
        "model": model,
        "max_tokens": 1000,
        "system": "You are the built-in assistant of ClaudeOS, a toy Linux-like OS shell written in Python. "
                  "Answer concisely in plain text suitable for a terminal (no markdown).",
        "messages": messages,
    }).encode()
    req = urllib.request.Request(
        "https://api.anthropic.com/v1/messages", data=body, method="POST",
        headers={"content-type": "application/json", "x-api-key": key,
                 "anthropic-version": "2023-06-01"})
    try:
        with urllib.request.urlopen(req, timeout=90) as r:
            data = json.loads(r.read().decode())
        return True, "".join(b.get("text", "") for b in data.get("content", []))
    except urllib.error.HTTPError as e:
        return False, f"API error {e.code}: {e.read().decode(errors='replace')[:300]}"
    except Exception as e:
        return False, f"Network error: {e}"


# ---------- help texts ----------
HELP = {
    "help": ("help [cmd]", "this list, or details about one command"),
    "whoami": ("whoami", "print your user name"),
    "id": ("id", "print user and group ids"),
    "hostname": ("hostname", "print the machine name"),
    "uname": ("uname [-a|-r|-m]", "system information"),
    "neofetch": ("neofetch", "pretty system summary with your real PC specs"),
    "lscpu": ("lscpu", "CPU details"),
    "free": ("free", "memory usage"),
    "df": ("df", "disk usage"),
    "top": ("top", "busiest processes (best with psutil installed)"),
    "ps": ("ps", "list processes"),
    "uptime": ("uptime", "how long ClaudeOS has been running"),
    "date": ("date", "current date and time"),
    "cal": ("cal", "calendar of this month"),
    "pwd": ("pwd", "print working directory"),
    "ls": ("ls [-l] [-a] [path]", "list files"),
    "cd": ("cd [dir]", "change directory (no argument = home)"),
    "cat": ("cat [file...]", "print files (or piped text)"),
    "echo": ("echo text", "print text; use > file or >> file to write"),
    "mkdir": ("mkdir dir...", "make directories"),
    "touch": ("touch file...", "create empty files"),
    "rm": ("rm [-r] path...", "remove files/directories"),
    "cp": ("cp src dst", "copy a file or directory"),
    "mv": ("mv src dst", "move or rename"),
    "tree": ("tree [path]", "show directory tree"),
    "find": ("find [path] [-name pat]", "search for files, e.g. find / -name '*.txt'"),
    "grep": ("grep [-i -n -v -c] pat [file...]", "search text (regex); also works on piped text"),
    "head": ("head [-n N] [file]", "first lines"),
    "tail": ("tail [-n N] [file]", "last lines"),
    "wc": ("wc [-l -w -c] [file]", "count lines, words, characters"),
    "sort": ("sort [-r] [-u] [file]", "sort lines"),
    "uniq": ("uniq [-c] [file]", "collapse repeated neighbouring lines"),
    "nano": ("nano file", "text editor (window mode: real editor window; terminal: simple editor)"),
    "calc": ("calc 2^10 + sqrt(9)", "calculator (sin cos sqrt log pi e ...); `open calc` = calculator window"),
    "cowsay": ("cowsay text", "a cow says things"),
    "python": ("python file.py | python -c \"code\"", "run Python from the ClaudeOS disk"),
    "alias": ("alias [name=command]", "show or define aliases"),
    "env": ("env", "show environment variables"),
    "export": ("export NAME=value", "set a variable, use it as $NAME"),
    "theme": ("theme [name]", "window colors: dark, matrix, amber, light"),
    "history": ("history", "commands you typed"),
    "clear": ("clear", "clear the screen (or Ctrl+L)"),
    "ask": ("ask [-n] question", "ask Claude; remembers the chat. -n = new chat. cat f | ask summarize"),
    "sudo": ("sudo ...", "nice try"),
    "reboot": ("reboot", "replay the boot sequence"),
    "open": ("open app|file|folder", "window mode: launch files, editor, monitor, calc, claude, settings, terminal, or open a path"),
    "exit": ("exit", "close this terminal (also: logout, quit)"),
    "shutdown": ("shutdown", "shut down ClaudeOS"),
}


# ---------- the shell ----------
class Shell:
    def __init__(self, user, host, vfs=None):
        self.user = user
        self.host = host
        self.vfs = vfs or VFS(user)
        self.shutdown_all = False
        self.cwd = f"/home/{user}"
        self.history = []
        self.running = True
        self.stdin = None
        self.capturing = False
        self.chat = []
        self.env = {"USER": user, "HOME": f"/home/{user}", "HOSTNAME": host,
                    "SHELL": "/bin/claudesh", "OS": "ClaudeOS"}
        self.aliases = {"ll": ["ls", "-l"], "la": ["ls", "-a"], "cls": ["clear"], "dir": ["ls"],
                        "man": ["help"], "edit": ["nano"], "vi": ["nano"], "vim": ["nano"],
                        "py": ["python"], "python3": ["python"], "quit": ["exit"]}
        self.commands = {
            "help": self.c_help, "whoami": self.c_whoami, "id": self.c_id, "hostname": self.c_hostname,
            "uname": self.c_uname, "neofetch": self.c_neofetch, "lscpu": self.c_lscpu,
            "free": self.c_free, "df": self.c_df, "top": self.c_top, "ps": self.c_ps,
            "uptime": self.c_uptime, "date": self.c_date, "cal": self.c_cal, "pwd": self.c_pwd,
            "ls": self.c_ls, "cd": self.c_cd, "cat": self.c_cat, "echo": self.c_echo,
            "mkdir": self.c_mkdir, "touch": self.c_touch, "rm": self.c_rm, "cp": self.c_cp,
            "mv": self.c_mv, "tree": self.c_tree, "find": self.c_find, "grep": self.c_grep,
            "head": self.c_head, "tail": self.c_tail, "wc": self.c_wc, "sort": self.c_sort,
            "uniq": self.c_uniq, "nano": self.c_nano, "calc": self.c_calc, "cowsay": self.c_cowsay,
            "python": self.c_python, "alias": self.c_alias, "env": self.c_env, "export": self.c_export,
            "theme": self.c_theme, "history": self.c_history, "clear": self.c_clear,
            "ask": self.c_ask, "sudo": self.c_sudo, "reboot": self.c_reboot,
            "exit": self.c_exit, "logout": self.c_exit, "shutdown": self.c_shutdown, "open": self.c_open,
        }

    # ----- prompt & main loop (terminal mode) -----
    def prompt(self):
        home = f"/home/{self.user}"
        shown = "~" + self.cwd[len(home):] if self.cwd.startswith(home) else self.cwd
        return (c(f"{self.user}@{self.host}", GREEN + ";" + BOLD) + ":" +
                c(shown, BLUE + ";" + BOLD) + "$ ")

    def run(self):
        while self.running:
            try:
                line = input(self.prompt()).strip()
            except (EOFError, KeyboardInterrupt):
                print()
                break
            if line:
                self.history.append(line)
                self.execute(line)
        self.vfs.save()
        print("System halted. Bye!")

    # ----- tab completion -----
    def completions(self, line):
        if " " not in line:
            names = sorted(set(self.commands) | set(self.aliases))
            return "", [n for n in names if n.startswith(line)]
        head, word = line.rsplit(" ", 1)
        head += " "
        d, base = posixpath.split(word)
        dirpath = self.vfs.resolve(self.cwd, d) if d else self.cwd
        prefix = (d if d.endswith("/") else d + "/") if d else ""
        out = []
        if self.vfs.is_dir(dirpath):
            for n in self.vfs.children(dirpath):
                if n.startswith(base) and (not n.startswith(".") or base.startswith(".")):
                    out.append(prefix + n + ("/" if self.vfs.is_dir(posixpath.join(dirpath, n)) else ""))
        return head, out

    # ----- execution -----
    def expand(self, t):
        env = dict(self.env, PWD=self.cwd)
        return re.sub(r"\$(?:\{(\w+)\}|(\w+))", lambda m: env.get(m.group(1) or m.group(2), m.group(0)), t)

    def execute(self, line):
        line = line.strip()
        if not line:
            return
        toks = tokenize(line)
        stages, cur, redirect, i = [], [], None, 0
        while i < len(toks):
            t = toks[i]
            if isinstance(t, Op):
                if t == "|":
                    if not cur:
                        print("syntax error near '|'")
                        return
                    stages.append(cur)
                    cur = []
                else:
                    if i + 1 >= len(toks) or isinstance(toks[i + 1], Op):
                        print(f"syntax error: expected a file name after '{t}'")
                        return
                    redirect = (str(t), self.expand(toks[i + 1]))
                    i += 1
            else:
                cur.append(self.expand(t))
            i += 1
        if toks and isinstance(toks[-1], Op) and toks[-1] == "|":
            print("syntax error: nothing after '|'")
            return
        if cur:
            stages.append(cur)
        if not stages:
            return
        data = None
        for idx, parts in enumerate(stages):
            if parts[0] in self.aliases:
                parts = self.aliases[parts[0]] + parts[1:]
            self.stdin = data
            if idx == len(stages) - 1 and not redirect:
                self.capturing = False
                self.run_cmd(parts)
            else:
                self.capturing = True
                buf = io.StringIO()
                with redirected(buf):
                    self.run_cmd(parts)
                data = ANSI.sub("", buf.getvalue())
        self.stdin = None
        self.capturing = False
        if redirect:
            op, target = redirect
            path = self.vfs.resolve(self.cwd, target)
            if self.vfs.is_dir(path) or not self.vfs.is_dir(posixpath.dirname(path)):
                print(f"cannot write to '{target}'")
                return
            old = (self.vfs.fs.get(path) or "") if op == ">>" else ""
            self.vfs.fs[path] = old + data
            self.vfs.save()

    def run_cmd(self, parts):
        name, args = parts[0], parts[1:]
        fn = self.commands.get(name)
        if not fn:
            print(f"{name}: command not found")
            guess = difflib.get_close_matches(name, list(self.commands), n=1)
            if guess:
                print(f"Did you mean '{guess[0]}'?")
            return
        try:
            fn(args)
        except (EOFError, KeyboardInterrupt):
            print()
        except Exception as e:
            print(f"{name}: error: {e}")

    # ----- helpers -----
    def sources(self, files, cmd):
        out = []
        if files:
            for name in files:
                p = self.vfs.resolve(self.cwd, name)
                if self.vfs.is_file(p):
                    out.append((name, self.vfs.fs[p]))
                elif self.vfs.is_dir(p):
                    print(f"{cmd}: {name}: Is a directory")
                else:
                    print(f"{cmd}: {name}: No such file")
        elif self.stdin is not None:
            out.append((None, self.stdin))
        else:
            print(f"{cmd}: missing file name (or pipe something into it)")
        return out

    def count_arg(self, a, default=10):
        n, rest, i = default, [], 0
        while i < len(a):
            x = a[i]
            if x == "-n" and i + 1 < len(a) and a[i + 1].lstrip("-").isdigit():
                n, i = int(a[i + 1]), i + 2
                continue
            if len(x) > 1 and x[0] == "-" and x[1:].isdigit():
                n, i = int(x[1:]), i + 1
                continue
            rest.append(x)
            i += 1
        return n, rest

    # ----- info commands -----
    def c_help(self, a):
        if a:
            name = self.aliases.get(a[0], [a[0]])[0]
            if name in HELP:
                usage, desc = HELP[name]
                print(f"{usage}\n  {desc}")
            else:
                print(f"help: no help for '{a[0]}'")
            return
        print(f"ClaudeOS {VERSION} - commands:")
        for name in sorted(HELP):
            usage, desc = HELP[name]
            print(f"  {usage:<34}{desc}")
        print("\nTips: pipes (a | b), redirects (> and >>), $VARIABLES, Tab completion,")
        print("      Up/Down for history. Try: neofetch | ls -l | ask hi")

    def c_whoami(self, a):
        print(self.user)

    def c_id(self, a):
        print(f"uid=1000({self.user}) gid=1000({self.user}) groups=1000({self.user})")

    def c_hostname(self, a):
        print(self.host)

    def c_uname(self, a):
        if "-a" in a:
            print(f"ClaudeOS {self.host} {VERSION}-python {platform.version()[:40]} "
                  f"{platform.machine()} {platform.python_implementation()}/{platform.python_version()}")
        elif "-r" in a:
            print(f"{VERSION}-python")
        elif "-m" in a:
            print(platform.machine())
        else:
            print("ClaudeOS")

    def c_lscpu(self, a):
        print(f"Architecture:        {platform.machine()}")
        print(f"CPU(s):              {os.cpu_count()}")
        print(f"Model name:          {get_cpu_name()}")
        print(f"Host OS:             {platform.system()} {platform.release()}")

    def c_free(self, a):
        total, used = get_ram()
        if total is None or used is None:
            print("free: memory info unavailable (pip install psutil may help)")
            return
        print(f"{'':<8}{'total':>10}{'used':>10}{'free':>10}")
        print(f"{'Mem:':<8}{total:>8}Mi{used:>8}Mi{total - used:>8}Mi")

    def c_df(self, a):
        root, t, u, f = disk_usage()
        gb = 2**30
        print(f"{'Filesystem':<14}{'Size':>8}{'Used':>8}{'Avail':>8}{'Use%':>6}  Mounted on")
        print(f"{'/dev/sda1':<14}{t / gb:>7.0f}G{u / gb:>7.0f}G{f / gb:>7.0f}G{u * 100 // t:>5}%  /")

    def c_uptime(self, a):
        print(f"up {fmt_uptime(time.time() - BOOT_TIME)}, 1 user")

    def c_date(self, a):
        print(time.strftime("%a %b %d %H:%M:%S %Y"))

    def c_cal(self, a):
        now = time.localtime()
        print(calendar.TextCalendar(0).formatmonth(now.tm_year, now.tm_mon))

    def c_ps(self, a):
        print("  PID TTY          TIME CMD")
        print(f"{1:>5} tty1     00:00:00 init")
        print(f"{os.getpid():>5} tty1     00:00:01 claudeos")
        print(f"{os.getpid() + 1:>5} tty1     00:00:00 ps")

    def c_top(self, a):
        total, used = get_ram()
        print(f"top - up {fmt_uptime(time.time() - BOOT_TIME)}, {os.cpu_count()} CPUs")
        if total and used is not None:
            print(f"Mem: {total} MiB total, {used} MiB used")
        if not psutil:
            print("\n(install psutil for the real process list: pip install psutil)")
            self.c_ps([])
            return
        procs = list(psutil.process_iter(["pid", "name", "memory_percent"]))
        for p in procs:
            try:
                p.cpu_percent(None)
            except Exception:
                pass
        time.sleep(0.4)
        rows = []
        for p in procs:
            try:
                rows.append((p.cpu_percent(None), p.info["memory_percent"] or 0, p.info["pid"], p.info["name"] or "?"))
            except Exception:
                pass
        rows.sort(reverse=True)
        print(f"\n{'PID':>7} {'%CPU':>6} {'%MEM':>6}  NAME")
        for cpu, mem, pid, name in rows[:10]:
            print(f"{pid:>7} {cpu:>6.1f} {mem:>6.1f}  {name}")

    def c_neofetch(self, a):
        total, used = get_ram()
        ram = f"{used}MiB / {total}MiB" if total and used is not None else (f"{total}MiB" if total else "unknown")
        art = [
            "   .--.    ",
            "  |o_o |   ",
            "  |:_/ |   ",
            " //   \\ \\  ",
            "(|     | ) ",
            "/'\\_   _/`\\",
            "\\___)=(___/",
        ]
        info = [
            c(f"{self.user}@{self.host}", GREEN + ";" + BOLD),
            "-" * (len(self.user) + len(self.host) + 1),
            f"{c('OS', YELLOW)}: ClaudeOS {VERSION} (on {platform.system()} {platform.release()})",
            f"{c('Host', YELLOW)}: {socket.gethostname()}",
            f"{c('Kernel', YELLOW)}: {VERSION}-python",
            f"{c('Uptime', YELLOW)}: {fmt_uptime(time.time() - BOOT_TIME)}",
            f"{c('Shell', YELLOW)}: claudesh",
            f"{c('CPU', YELLOW)}: {get_cpu_name()} ({os.cpu_count()})",
            f"{c('Memory', YELLOW)}: {ram}",
            f"{c('Python', YELLOW)}: {platform.python_version()}",
        ]
        for i in range(max(len(art), len(info))):
            left = art[i] if i < len(art) else " " * 11
            right = info[i] if i < len(info) else ""
            print(c(left, CYAN) + "   " + right)

    # ----- files -----
    def c_pwd(self, a):
        print(self.cwd)

    def c_ls(self, a):
        flags, paths = split_flags(a)
        long, show_all = "l" in flags, "a" in flags
        target = self.vfs.resolve(self.cwd, paths[0]) if paths else self.cwd
        if self.vfs.is_file(target):
            print(posixpath.basename(target))
            return
        if not self.vfs.is_dir(target):
            print(f"ls: cannot access '{paths[0] if paths else target}': No such file or directory")
            return
        names = [n for n in self.vfs.children(target) if show_all or not n.startswith(".")]
        for name in names:
            full = posixpath.join(target, name)
            isdir = self.vfs.is_dir(full)
            shown = c(name, BLUE + ";" + BOLD) if isdir else name
            if long:
                size = 4096 if isdir else len(self.vfs.fs[full])
                print(f"{'d' if isdir else '-'}rwxr-xr-x 1 {self.user} {self.user} {size:>6} {shown}")
            elif self.capturing:
                print(name)
            else:
                print(shown, end="  ")
        if not long and names and not self.capturing:
            print()

    def c_cd(self, a):
        target = self.vfs.resolve(self.cwd, a[0] if a else "~")
        if self.vfs.is_dir(target):
            self.cwd = target
        else:
            print(f"cd: {a[0] if a else '~'}: No such directory")

    def c_cat(self, a):
        for _, content in self.sources(a, "cat"):
            print(content, end="" if content.endswith("\n") or not content else "\n")

    def c_echo(self, a):
        print(" ".join(a))

    def c_mkdir(self, a):
        flags, names = split_flags(a)
        for name in names:
            p = self.vfs.resolve(self.cwd, name)
            if p in self.vfs.fs:
                print(f"mkdir: cannot create '{name}': exists")
            elif "p" in flags:
                cur = "/"
                for part in p.strip("/").split("/"):
                    cur = posixpath.join(cur, part)
                    if cur not in self.vfs.fs:
                        self.vfs.fs[cur] = None
            elif not self.vfs.is_dir(posixpath.dirname(p)):
                print(f"mkdir: cannot create '{name}': no parent directory (use -p)")
            else:
                self.vfs.fs[p] = None
        self.vfs.save()

    def c_touch(self, a):
        for name in a:
            p = self.vfs.resolve(self.cwd, name)
            if p not in self.vfs.fs and self.vfs.is_dir(posixpath.dirname(p)):
                self.vfs.fs[p] = ""
        self.vfs.save()

    def c_rm(self, a):
        flags, names = split_flags(a)
        recursive = "r" in flags or "R" in flags
        for name in names:
            p = self.vfs.resolve(self.cwd, name)
            if p == "/" or p not in self.vfs.fs:
                if "f" not in flags:
                    print(f"rm: cannot remove '{name}': No such file or directory")
            elif self.vfs.is_dir(p):
                if not recursive and self.vfs.children(p):
                    print(f"rm: cannot remove '{name}': Is a non-empty directory (use -r)")
                    continue
                for k in self.vfs.under(p):
                    del self.vfs.fs[k]
            else:
                del self.vfs.fs[p]
        self.vfs.save()

    def _copy_move(self, a, move):
        cmd = "mv" if move else "cp"
        _, args = split_flags(a)
        if len(args) != 2:
            print(f"usage: {cmd} source destination")
            return
        src = self.vfs.resolve(self.cwd, args[0])
        dst = self.vfs.resolve(self.cwd, args[1])
        if src not in self.vfs.fs or src == "/":
            print(f"{cmd}: cannot stat '{args[0]}': No such file or directory")
            return
        if self.vfs.is_dir(dst):
            dst = posixpath.join(dst, posixpath.basename(src))
        if dst == src:
            return
        if dst.startswith(src + "/"):
            print(f"{cmd}: cannot copy a directory into itself")
            return
        if not self.vfs.is_dir(posixpath.dirname(dst)):
            print(f"{cmd}: cannot create '{args[1]}': no such directory")
            return
        if self.vfs.is_dir(src) and self.vfs.is_file(dst):
            print(f"{cmd}: cannot overwrite a file with a directory")
            return
        items = [(k, dst + k[len(src):]) for k in self.vfs.under(src)]
        for old, new in items:
            self.vfs.fs[new] = self.vfs.fs[old]
        if move:
            for old, _ in items:
                del self.vfs.fs[old]
        self.vfs.save()

    def c_cp(self, a):
        self._copy_move(a, False)

    def c_mv(self, a):
        self._copy_move(a, True)

    def c_tree(self, a, path=None, prefix=""):
        path = path or (self.vfs.resolve(self.cwd, a[0]) if a else self.cwd)
        if prefix == "":
            print(path)
        kids = [k for k in self.vfs.children(path) if not k.startswith(".")]
        for i, name in enumerate(kids):
            last = i == len(kids) - 1
            print(prefix + ("└── " if last else "├── ") + name)
            full = posixpath.join(path, name)
            if self.vfs.is_dir(full):
                self.c_tree(a, full, prefix + ("    " if last else "│   "))

    def c_find(self, a):
        pattern, path, i = None, None, 0
        while i < len(a):
            if a[i] == "-name" and i + 1 < len(a):
                pattern, i = a[i + 1], i + 2
            else:
                path, i = a[i], i + 1
        start = self.vfs.resolve(self.cwd, path) if path else self.cwd
        if start not in self.vfs.fs:
            print(f"find: '{path}': No such file or directory")
            return
        for k in self.vfs.under(start):
            if pattern is None or fnmatch.fnmatch(posixpath.basename(k), pattern):
                print(k)

    def c_nano(self, a):
        if not a:
            print("usage: nano file")
            return
        path = self.vfs.resolve(self.cwd, a[0])
        if self.vfs.is_dir(path) or not self.vfs.is_dir(posixpath.dirname(path)):
            print(f"nano: cannot edit '{a[0]}'")
            return
        if UI:
            UI.edit(path)
            return
        print(f"Simple editor for {path}. Type lines; ':wq' saves, ':q' cancels.")
        old = self.vfs.fs.get(path)
        if old:
            print("(current content is shown; new text will REPLACE it)")
            print(old, end="" if old.endswith("\n") else "\n")
            print("-" * 20)
        lines = []
        while True:
            line = input()
            if line == ":wq":
                self.vfs.fs[path] = "\n".join(lines) + ("\n" if lines else "")
                self.vfs.save()
                print("saved.")
                return
            if line == ":q":
                print("cancelled.")
                return
            lines.append(line)

    # ----- text tools -----
    def c_grep(self, a):
        flags, rest = split_flags(a)
        if not rest:
            print("usage: grep [-i -n -v -c] pattern [file...]")
            return
        pat, files = rest[0], rest[1:]
        fl = re.I if "i" in flags else 0
        try:
            rx = re.compile(pat, fl)
        except re.error:
            rx = re.compile(re.escape(pat), fl)
        multi = len(files) > 1
        for name, content in self.sources(files, "grep"):
            count = 0
            for n, line in enumerate(content.splitlines(), 1):
                if bool(rx.search(line)) != ("v" in flags):
                    count += 1
                    if "c" not in flags:
                        pre = (f"{name}:" if multi else "") + (f"{n}:" if "n" in flags else "")
                        print(pre + line)
            if "c" in flags:
                print((f"{name}:" if multi else "") + str(count))

    def c_head(self, a):
        n, files = self.count_arg(a)
        for _, content in self.sources(files, "head"):
            print("\n".join(content.splitlines()[:n]))

    def c_tail(self, a):
        n, files = self.count_arg(a)
        for _, content in self.sources(files, "tail"):
            lines = content.splitlines()
            print("\n".join(lines[-n:] if n else []))

    def c_wc(self, a):
        flags, files = split_flags(a)
        for name, content in self.sources(files, "wc"):
            l, w, ch = content.count("\n"), len(content.split()), len(content)
            parts = []
            if "l" in flags:
                parts.append(l)
            if "w" in flags:
                parts.append(w)
            if "c" in flags:
                parts.append(ch)
            if not parts:
                parts = [l, w, ch]
            print(" ".join(f"{x:>6}" for x in parts) + (f" {name}" if name else ""))

    def c_sort(self, a):
        flags, files = split_flags(a)
        for _, content in self.sources(files, "sort"):
            lines = sorted(content.splitlines(), reverse="r" in flags)
            if "u" in flags:
                lines = sorted(set(lines), reverse="r" in flags)
            print("\n".join(lines))

    def c_uniq(self, a):
        flags, files = split_flags(a)
        for _, content in self.sources(files, "uniq"):
            prev, cnt = None, 0
            out = []
            for line in content.splitlines():
                if line == prev:
                    cnt += 1
                else:
                    if prev is not None:
                        out.append((cnt, prev))
                    prev, cnt = line, 1
            if prev is not None:
                out.append((cnt, prev))
            for cnt, line in out:
                print(f"{cnt:>6} {line}" if "c" in flags else line)

    # ----- fun & tools -----
    def c_calc(self, a):
        expr = " ".join(a).replace("^", "**")
        if not expr and self.stdin:
            expr = self.stdin
        if not expr:
            print("usage: calc 2^10 + sqrt(9)")
            return
        try:
            r = safe_eval(expr)
            print(int(r) if isinstance(r, float) and r.is_integer() and abs(r) < 1e15 else r)
        except ZeroDivisionError:
            print("calc: division by zero")
        except Exception as e:
            print(f"calc: {e}")

    def c_cowsay(self, a):
        msg = " ".join(a) or (self.stdin or "").strip() or "moo"
        lines = textwrap.wrap(msg, 40) or [msg]
        w = max(len(l) for l in lines)
        print(" " + "_" * (w + 2))
        if len(lines) == 1:
            print(f"< {lines[0]:<{w}} >")
        else:
            for i, l in enumerate(lines):
                l1, l2 = ("/", "\\") if i == 0 else (("\\", "/") if i == len(lines) - 1 else ("|", "|"))
                print(f"{l1} {l:<{w}} {l2}")
        print(" " + "-" * (w + 2))
        print(r"        \   ^__^")
        print(r"         \  (oo)\_______")
        print(r"            (__)\       )\/\ ")
        print(r"                ||----w |")
        print(r"                ||     ||")

    def c_python(self, a):
        if not a:
            print('usage: python file.py   or   python -c "print(1+1)"')
            return
        if a[0] == "-c":
            code = " ".join(a[1:])
        else:
            p = self.vfs.resolve(self.cwd, a[0])
            if not self.vfs.is_file(p):
                print(f"python: can't open file '{a[0]}'")
                return
            code = self.vfs.fs[p]

        def no_input(*_):
            raise RuntimeError("input() is not supported inside ClaudeOS window mode")

        env = {"__name__": "__main__", "ClaudeOS": self}
        if UI:
            env["input"] = no_input
        try:
            exec(compile(code, a[0], "exec"), env)
        except SystemExit:
            pass
        except Exception:
            traceback.print_exc(file=sys.stdout)

    def c_alias(self, a):
        if not a:
            for k, v in sorted(self.aliases.items()):
                print(f"alias {k}='{' '.join(v)}'")
            return
        for item in a:
            if "=" in item:
                k, v = item.split("=", 1)
                if k and v.split():
                    self.aliases[k] = v.split()
                    continue
            print("alias: usage: alias name='command args'")

    def c_env(self, a):
        for k, v in sorted(dict(self.env, PWD=self.cwd).items()):
            print(f"{k}={v}")

    def c_export(self, a):
        if not a:
            return self.c_env([])
        for item in a:
            if "=" in item and item.split("=", 1)[0].isidentifier():
                k, v = item.split("=", 1)
                self.env[k] = v
            else:
                print("export: usage: export NAME=value")

    def c_theme(self, a):
        names = ", ".join(THEMES)
        if not a or a[0] not in THEMES:
            print(f"themes: {names}" + (f"\ntheme: unknown theme '{a[0]}'" if a else ""))
            return
        if not UI:
            print("theme: only available in window mode")
            return
        UI.theme(a[0])

    def c_history(self, a):
        for i, h in enumerate(self.history, 1):
            print(f"{i:>4}  {h}")

    def c_clear(self, a):
        if USE_COLOR:
            print("\033[2J\033[H", end="")
        else:
            print("\n" * 40)

    def c_sudo(self, a):
        print(f"{self.user} is not in the sudoers file. This incident will be reported.")

    def c_ask(self, a):
        if a and a[0] in ("-n", "--new"):
            self.chat = []
            print("Started a new conversation.")
            a = a[1:]
            if not a and self.stdin is None:
                return
        q = " ".join(a)
        if self.stdin:
            q = (q + "\n\n---\n" + self.stdin) if q else self.stdin
        if not q:
            print("usage: ask <question>      (cat file | ask summarize this)")
            return
        self.chat.append({"role": "user", "content": q})
        msgs = self.chat[-19:]
        if msgs[0]["role"] != "user":
            msgs = msgs[1:]
        print(c("claude> ", CYAN) + "thinking...")
        ok, reply = ask_claude(msgs)
        if ok:
            self.chat.append({"role": "assistant", "content": reply})
        else:
            self.chat.pop()
        print(reply)

    def c_reboot(self, a):
        self.cwd = f"/home/{self.user}"
        print("Rebooting...")
        time.sleep(0.5)
        boot()
        welcome()

    def c_shutdown(self, a):
        print("Shutting down...")
        self.shutdown_all = True
        self.running = False

    def c_open(self, a):
        if not a:
            print("usage: open files | editor | monitor | calc | claude | settings | terminal | <path>")
            return
        if not UI:
            print("open: only available in window mode")
            return
        name = a[0].lower()
        if name in dict(APPS):
            UI.launch(name)
            return
        p = self.vfs.resolve(self.cwd, a[0])
        if self.vfs.is_dir(p):
            UI.launch("files", p)
        elif self.vfs.is_file(p):
            UI.edit(p)
        else:
            print(f"open: '{a[0]}': no such app, file or folder")

    def c_exit(self, a):
        self.running = False


# ---------- boot ----------
def boot():
    if USE_COLOR:
        print("\033[2J\033[H", end="")
    steps = ["Loading kernel", "Mounting virtual filesystem", "Starting network (pretend)",
             "Starting claudesh", "Waking up Claude"]
    print(c(f"ClaudeOS {VERSION}", CYAN + ";" + BOLD))
    for s in steps:
        time.sleep(0.25)
        print(f"[ {c('OK', GREEN)} ] {s}")
    print()


def welcome():
    print(f"Welcome to ClaudeOS {VERSION} ({platform.machine()})  -  type 'help'. Tab completes, Up/Down = history.\n")


def clean_user(name):
    return "".join(ch for ch in name.lower() if ch.isalnum() or ch in "_-") or "user"


def main_terminal():
    boot()
    default_user = clean_user(getpass.getuser())
    user = clean_user(input(f"login [{default_user}]: ").strip() or default_user)
    print()
    welcome()
    Shell(user, "claudeos").run()


# ======================= DESKTOP (tkinter) =======================
if tk:
    from tkinter import messagebox, simpledialog, ttk

UI_FONT = {"win32": "Segoe UI", "darwin": "Helvetica Neue"}.get(sys.platform, "DejaVu Sans")
MONO_FONT = {"win32": "Consolas", "darwin": "Menlo"}.get(sys.platform, "DejaVu Sans Mono")

APPS = [("terminal", "Terminal"), ("files", "Files"), ("editor", "Editor"), ("claude", "Claude"),
        ("monitor", "Monitor"), ("calc", "Calculator"), ("settings", "Settings")]
APP_SIZE = {"terminal": (740, 440), "files": (660, 420), "editor": (720, 480), "claude": (560, 580),
            "monitor": (600, 470), "calc": (300, 440), "settings": (540, 540)}
PY_KEYWORDS = ("and as assert async await break class continue def del elif else except False finally for from "
               "global if import in is lambda None nonlocal not or pass raise return True try while with yield").split()


def mix(c1, c2, t):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(round(x + (y - x) * t)) for x, y in zip(a, b))


_cpu_prev = [None]


def get_cpu_percent():
    """Overall CPU load in percent (None if this platform can't tell)."""
    try:
        if psutil:
            return psutil.cpu_percent(None)
        if sys.platform.startswith("linux"):
            with open("/proc/stat") as f:
                v = [int(x) for x in f.readline().split()[1:]]
            idle, total = v[3] + (v[4] if len(v) > 4 else 0), sum(v[:8])
        elif sys.platform == "win32":
            import ctypes

            class FT(ctypes.Structure):
                _fields_ = [("lo", ctypes.c_uint32), ("hi", ctypes.c_uint32)]
            i, k, u = FT(), FT(), FT()
            ctypes.windll.kernel32.GetSystemTimes(ctypes.byref(i), ctypes.byref(k), ctypes.byref(u))
            val = lambda x: (x.hi << 32) | x.lo
            idle, total = val(i), val(k) + val(u)
        else:
            return None
        prev, _cpu_prev[0] = _cpu_prev[0], (idle, total)
        if not prev:
            return 0.0
        di, dt = idle - prev[0], total - prev[1]
        return max(0.0, min(100.0, 100.0 * (1 - di / dt))) if dt > 0 else 0.0
    except Exception:
        return None


def draw_icon(cv, kind, x, y, s, tags, th):
    """Vector app icons drawn on a canvas (no emoji, no image files)."""
    k = s / 48.0

    def pts(p):
        return [(x + v * k) if i % 2 == 0 else (y + v * k) for i, v in enumerate(p)]

    def R(*p, **kw):
        cv.create_rectangle(*pts(p), tags=tags, **kw)

    def L(*p, **kw):
        cv.create_line(*pts(p), tags=tags, capstyle="round", **kw)

    def P(*p, **kw):
        cv.create_polygon(*pts(p), tags=tags, **kw)

    def O(*p, **kw):
        cv.create_oval(*pts(p), tags=tags, **kw)

    def T(px, py, text, size, **kw):
        cv.create_text(x + px * k, y + py * k, text=text, font=("Courier", max(7, int(size * k)), "bold"),
                       tags=tags, **kw)

    acc = th["accent"]
    if kind == "terminal":
        R(3, 8, 45, 41, fill="#12141a", outline=acc, width=2)
        R(3, 8, 45, 15, fill=mix("#12141a", acc, .35), outline="")
        T(24, 28, ">_", 15, fill=acc)
    elif kind == "files":
        P(4, 12, 19, 12, 23, 17, 44, 17, 44, 40, 4, 40, fill="#d9a53a", outline="#a57a1c")
        R(4, 21, 44, 40, fill="#f3c969", outline="#a57a1c")
    elif kind == "editor":
        R(10, 4, 38, 44, fill="#f7f7f7", outline="#8a929e", width=2)
        for i in range(5):
            L(15, 13 + i * 6, 33 - (i % 2) * 7, 13 + i * 6, fill="#8a929e", width=2)
        L(28, 40, 41, 20, fill=acc, width=4)
    elif kind == "claude":
        O(4, 4, 44, 44, fill="#d97757", outline="")
        for ang in range(0, 360, 45):
            import math as _m
            dx, dy = _m.cos(_m.radians(ang)), _m.sin(_m.radians(ang))
            L(24 + dx * 5, 24 + dy * 5, 24 + dx * 15, 24 + dy * 15, fill="#fff4ec", width=4)
    elif kind == "monitor":
        R(4, 7, 44, 36, fill="#0f1318", outline="#5a6270", width=2)
        L(8, 29, 16, 20, 22, 27, 30, 13, 40, 19, fill="#5af78e", width=2)
        R(18, 36, 30, 41, fill="#5a6270", outline="")
        R(12, 41, 36, 44, fill="#5a6270", outline="")
    elif kind == "calc":
        R(8, 4, 40, 44, fill="#2b2f38", outline="#9aa0a6", width=2)
        R(12, 8, 36, 17, fill="#9ae6b4", outline="")
        for r in range(3):
            for c in range(3):
                R(12 + c * 9, 22 + r * 7, 18 + c * 9, 27 + r * 7, fill="#cfd4dc", outline="")
    elif kind == "settings":
        for a in ((24, 2, 24, 46), (2, 24, 46, 24), (8, 8, 40, 40), (40, 8, 8, 40)):
            L(*a, fill="#8a93a3", width=6)
        O(8, 8, 40, 40, fill="#8a93a3", outline="#5a6270", width=2)
        O(18, 18, 30, 30, fill=th["panel"], outline="#5a6270", width=2)


def make_file_icons():
    d = tk.PhotoImage(width=18, height=16)
    d.put("#d9a53a", to=(0, 2, 8, 5))
    d.put("#d9a53a", to=(0, 3, 18, 16))
    d.put("#f3c969", to=(0, 6, 18, 16))
    f = tk.PhotoImage(width=18, height=16)
    f.put("#8a929e", to=(3, 0, 15, 16))
    f.put("#f7f7f7", to=(4, 1, 14, 15))
    for y in (4, 7, 10):
        f.put("#8a929e", to=(6, y, 12, y + 1))
    return {"dir": d, "file": f}


class _QW:
    """Writer that drops everything into a queue (used by terminal windows)."""
    def __init__(self, q):
        self.q = q

    def write(self, s):
        if s:
            self.q.put(("text", s))
        return len(s)

    def flush(self):
        pass


class UIBridge:
    """Lets shell commands (running in worker threads) ask the desktop to do things safely."""
    def __init__(self, dsk):
        self.dsk = dsk

    def edit(self, path):
        self.dsk.call(self.dsk.open_editor, path)

    def theme(self, name):
        self.dsk.call(self.dsk.set_theme, name)

    def launch(self, kind, arg=None):
        self.dsk.call(self.dsk.launch, kind, arg)


def paint_tree(w, th):
    """Colors a widget and all its children according to the theme (and optional _role tags)."""
    role = getattr(w, "_role", None)
    if role == "skip":
        return
    try:
        cls = w.winfo_class()
        if role == "term_frame":
            w.configure(bg=th["bg"])
        elif role == "term":
            w.configure(bg=th["bg"], fg=th["fg"], insertbackground=th["fg"], selectbackground=th["sel"],
                        selectforeground=th["fg"])
        elif role == "term_entry":
            w.configure(bg=th["bg"], fg=th["entry"], insertbackground=th["entry"])
        elif role == "prompt":
            w.configure(bg=th["bg"], fg=th["pal"]["32"])
        elif role == "dim":
            w.configure(bg=th["panel"], fg=mix(th["panelfg"], th["panel"], .45))
        elif role == "accent_btn":
            w.configure(bg=th["accent"], fg="#ffffff", activebackground=mix(th["accent"], "#000000", .2),
                        activeforeground="#ffffff", relief="flat", bd=0, highlightthickness=0)
        elif cls == "Frame":
            w.configure(bg=th["panel"])
        elif cls == "Label":
            w.configure(bg=th["panel"], fg=th["panelfg"])
        elif cls == "Button":
            w.configure(bg=th["btn"], fg=th["panelfg"], activebackground=th["sel"], activeforeground=th["panelfg"],
                        relief="flat", bd=0, highlightthickness=0, cursor="hand2")
        elif cls == "Entry":
            w.configure(bg=th["field"], fg=th["panelfg"], insertbackground=th["panelfg"], relief="flat",
                        highlightthickness=1, highlightbackground=th["border"], highlightcolor=th["accent"],
                        disabledbackground=th["field"], disabledforeground=th["panelfg"])
        elif cls == "Text":
            w.configure(bg=th["field"], fg=th["panelfg"], insertbackground=th["panelfg"],
                        selectbackground=th["sel"], selectforeground=th["panelfg"], relief="flat",
                        highlightthickness=0)
        elif cls == "Scrollbar":
            w.configure(bg=th["title"], troughcolor=th["panel"], activebackground=th["accent"], relief="flat", bd=0,
                        highlightthickness=0)
        elif cls == "Scale":
            w.configure(bg=th["panel"], fg=th["panelfg"], troughcolor=th["field"], activebackground=th["accent"],
                        highlightthickness=0, bd=0)
    except tk.TclError:
        pass
    for ch in w.winfo_children():
        paint_tree(ch, th)


# ---------------------------------------------------------------- window manager
class Win:
    TB = 30
    MIN_W, MIN_H = 300, 200

    def __init__(self, dsk, title, w, h, kind):
        self.dsk, self.title, self.kind = dsk, title, kind
        self.minimized = self.maxed = False
        self.alive = True
        self.saved = None
        self.app = None
        self._tbbg = "#000000"
        d = dsk.desk
        self.frame = tk.Frame(d, bd=0, highlightthickness=1)
        self.tb = tk.Frame(self.frame, height=self.TB)
        self.tb.pack(side="top", fill="x")
        self.tb.pack_propagate(False)
        self.lbl = tk.Label(self.tb, text=title, anchor="w", padx=10, font=dsk.f_bold)
        self.lbl.pack(side="left", fill="both", expand=True)
        self.btn = {}
        for key, txt in (("close", "×"), ("max", "□"), ("min", "–")):
            b = tk.Label(self.tb, text=txt, width=4, font=dsk.f_ui)
            b.pack(side="right", fill="y")
            b.bind("<Button-1>", lambda e, k=key: self.on_btn(k))
            b.bind("<Enter>", lambda e, k=key: self.hover(k, True))
            b.bind("<Leave>", lambda e, k=key: self.hover(k, False))
            self.btn[key] = b
        self.body = tk.Frame(self.frame)
        self.body.pack(fill="both", expand=True)
        self.grip = tk.Canvas(self.frame, width=14, height=14, highlightthickness=0, bd=0)
        try:
            self.grip.configure(cursor="size_nw_se")
        except tk.TclError:
            pass
        self.grip.place(relx=1.0, rely=1.0, anchor="se")
        for wdg in (self.tb, self.lbl):
            wdg.bind("<ButtonPress-1>", self.press)
            wdg.bind("<B1-Motion>", self.drag)
            wdg.bind("<Double-Button-1>", lambda e: self.toggle_max())
        self.grip.bind("<ButtonPress-1>", self.gpress)
        self.grip.bind("<B1-Motion>", self.gdrag)
        self.frame.bind("<ButtonPress-1>", lambda e: dsk.activate(self), add="+")
        dw, dh = max(dsk.desk.winfo_width(), 700), max(dsk.desk.winfo_height(), 450)
        x, y = dsk.next_pos()
        w, h = min(w, dw - 20), min(h, dh - 20)
        x, y = max(0, min(x, dw - w - 10)), max(0, min(y, dh - h - 10))
        self.geo = [x, y, w, h]
        self.apply_geo()

    # --- geometry ---
    def apply_geo(self):
        if self.maxed:
            self.fit()
        else:
            x, y, w, h = self.geo
            self.frame.place(x=x, y=y, width=w, height=h)

    def fit(self):
        d = self.dsk.desk
        self.frame.place(x=0, y=0, width=d.winfo_width(), height=d.winfo_height())

    def press(self, e):
        self.dsk.focus(self)
        if not self.maxed:
            self._off = (e.x_root - self.frame.winfo_rootx(), e.y_root - self.frame.winfo_rooty())

    def drag(self, e):
        if self.maxed or not hasattr(self, "_off"):
            return
        d = self.dsk.desk
        x = e.x_root - d.winfo_rootx() - self._off[0]
        y = e.y_root - d.winfo_rooty() - self._off[1]
        self.geo[1] = max(0, min(y, d.winfo_height() - self.TB))
        self.geo[0] = max(-self.geo[2] + 90, min(x, d.winfo_width() - 90))
        self.apply_geo()

    def gpress(self, e):
        self.dsk.focus(self)
        self._rs = (e.x_root, e.y_root, self.geo[2], self.geo[3])

    def gdrag(self, e):
        if self.maxed or not hasattr(self, "_rs"):
            return
        x0, y0, w0, h0 = self._rs
        self.geo[2] = max(self.MIN_W, w0 + e.x_root - x0)
        self.geo[3] = max(self.MIN_H, h0 + e.y_root - y0)
        self.apply_geo()

    # --- state ---
    def on_btn(self, key):
        {"close": self.close, "max": self.toggle_max, "min": self.minimize}[key]()

    def toggle_max(self):
        if self.maxed:
            self.maxed = False
            if self.saved:
                self.geo = list(self.saved)
        else:
            self.saved = list(self.geo)
            self.maxed = True
        self.apply_geo()
        self.dsk.focus(self)

    def minimize(self):
        self.minimized = True
        self.frame.place_forget()
        self.dsk.window_hidden(self)

    def restore(self):
        self.minimized = False
        self.apply_geo()
        self.dsk.focus(self)

    def close(self):
        if self.app is not None and hasattr(self.app, "on_close") and self.app.on_close() is False:
            return
        self.alive = False
        try:
            self.frame.destroy()
        except tk.TclError:
            pass
        self.dsk.window_closed(self)

    def set_title(self, t):
        self.title = t
        self.lbl.configure(text=t)
        self.dsk.refresh_taskbar()

    def finish(self, app):
        self.app = app
        self.bind_focus(self.body)
        self.restyle()
        self.dsk.focus(self)

    def bind_focus(self, w):
        w.bind("<ButtonPress-1>", lambda e: self.dsk.activate(self), add="+")
        for ch in w.winfo_children():
            self.bind_focus(ch)

    # --- look ---
    def hover(self, key, inside):
        b = self.btn[key]
        th = self.dsk.theme
        if inside:
            b.configure(bg="#e5484d" if key == "close" else th["sel"], fg="#ffffff" if key == "close" else th["titlefg"])
        else:
            b.configure(bg=self._tbbg, fg=self.lbl.cget("fg"))

    def restyle_chrome(self):
        th = self.dsk.theme
        act = self.dsk.active is self
        self._tbbg = th["title"] if act else mix(th["title"], th["panel"], .6)
        fg = th["titlefg"] if act else mix(th["titlefg"], th["panel"], .5)
        edge = th["accent"] if act else th["border"]
        self.frame.configure(bg=th["panel"], highlightbackground=edge, highlightcolor=edge)
        self.tb.configure(bg=self._tbbg)
        self.lbl.configure(bg=self._tbbg, fg=fg)
        for b in self.btn.values():
            b.configure(bg=self._tbbg, fg=fg)
        self.grip.configure(bg=th["panel"])
        self.grip.delete("all")
        self.grip.create_polygon(14, 2, 14, 14, 2, 14, fill=edge, outline="")

    def restyle(self):
        self.restyle_chrome()
        paint_tree(self.body, self.dsk.theme)
        if self.app is not None and hasattr(self.app, "restyle"):
            self.app.restyle()


# ---------------------------------------------------------------- Terminal app
class TerminalApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win = dsk, win
        self.shell = Shell(dsk.user, dsk.host, vfs=dsk.vfs)
        self.q = queue.Queue()
        self.fg, self.is_bold = None, False
        self.tags = set()
        self.busy = True
        self.history, self.hist_i = [], 0
        b = win.body
        self.row = tk.Frame(b)
        self.row._role = "term_frame"
        self.row.pack(side="bottom", fill="x")
        self.frame = tk.Frame(b)
        self.frame._role = "term_frame"
        self.frame.pack(side="top", fill="both", expand=True)
        self.text = tk.Text(self.frame, wrap="word", bd=0, highlightthickness=0, padx=8, pady=6,
                            state="disabled", cursor="arrow")
        self.text._role = "term"
        self.sb = tk.Scrollbar(self.frame, command=self.text.yview)
        self.text.configure(yscrollcommand=self.sb.set)
        self.sb.pack(side="right", fill="y")
        self.text.pack(side="left", fill="both", expand=True)
        self.prompt_lbl = tk.Label(self.row, text="")
        self.prompt_lbl._role = "prompt"
        self.prompt_lbl.pack(side="left", padx=(8, 0))
        self.entry = tk.Entry(self.row, bd=0, highlightthickness=0)
        self.entry._role = "term_entry"
        self.entry.pack(side="left", fill="x", expand=True, padx=6, pady=7)
        self.entry.bind("<Return>", self.on_enter)
        self.entry.bind("<Up>", self.on_up)
        self.entry.bind("<Down>", self.on_down)
        self.entry.bind("<Tab>", self.on_tab)
        self.entry.bind("<Control-l>", lambda e: self.clear())
        self.entry.bind("<Control-c>", self.on_copy)
        self.text.bind("<ButtonRelease-1>", lambda e: None if self.text.tag_ranges("sel") else self.entry.focus_set())
        self.apply_font()
        self.update_prompt()
        threading.Thread(target=self.banner, daemon=True).start()
        dsk.root.after(30, self.pump)

    def on_focus(self):
        self.entry.focus_set()

    def banner(self):
        with redirected(_QW(self.q)):
            welcome()
            self.shell.execute("neofetch")
        self.q.put(("done", None))

    # --- fonts & colors ---
    def apply_font(self):
        f = (MONO_FONT, self.dsk.font_size)
        self.text.configure(font=f)
        self.entry.configure(font=f)
        self.prompt_lbl.configure(font=(MONO_FONT, self.dsk.font_size, "bold"))
        for t in self.tags:
            self.style_tag(t)

    def restyle(self):
        self.apply_font()

    def style_tag(self, name):
        code, b = name.split("_")
        col = self.dsk.theme["pal"].get(code, self.dsk.theme["fg"])
        f = (MONO_FONT, self.dsk.font_size, "bold") if b == "1" else (MONO_FONT, self.dsk.font_size)
        self.text.tag_configure(name, foreground=col, font=f)

    def tag_for(self):
        name = f"{self.fg or 'x'}_{int(self.is_bold)}"
        if name not in self.tags:
            self.tags.add(name)
            self.style_tag(name)
        return name

    # --- output ---
    def clear(self):
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        self.text.configure(state="disabled")
        return "break"

    def render(self, s):
        self.text.configure(state="normal")
        pos = 0
        for m in ANSI.finditer(s):
            if m.start() > pos:
                self.text.insert("end", s[pos:m.start()], self.tag_for())
            pos = m.end()
            params, kind = m.group(1), m.group(2)
            if kind == "m":
                for code in (params or "0").split(";"):
                    if code in ("0", ""):
                        self.fg, self.is_bold = None, False
                    elif code == "1":
                        self.is_bold = True
                    elif code in self.dsk.theme["pal"]:
                        self.fg = code
            elif kind == "J":
                self.text.delete("1.0", "end")
        if pos < len(s):
            self.text.insert("end", s[pos:], self.tag_for())
        self.text.configure(state="disabled")
        self.text.see("end")

    def update_prompt(self):
        self.prompt_lbl.configure(text=ANSI.sub("", self.shell.prompt()))

    def pump(self):
        if not self.win.alive:
            return
        try:
            while True:
                kind, data = self.q.get_nowait()
                if kind == "text":
                    self.render(data)
                elif kind == "done":
                    self.busy = False
                    self.dsk.fs_changed()
                    if not self.shell.running:
                        if self.shell.shutdown_all:
                            self.dsk.shutdown()
                        else:
                            self.win.close()
                        return
                    self.update_prompt()
        except queue.Empty:
            pass
        self.dsk.root.after(30, self.pump)

    # --- input ---
    def submit(self, line):
        if self.busy:
            return False
        self.render(self.shell.prompt() + line + "\n")
        if not line.strip():
            return True
        self.history.append(line)
        self.shell.history.append(line)
        self.hist_i = len(self.history)
        self.busy = True
        threading.Thread(target=self.worker, args=(line,), daemon=True).start()
        return True

    def worker(self, line):
        with redirected(_QW(self.q)):
            try:
                self.shell.execute(line)
            except Exception as e:
                print(f"error: {e}")
        self.q.put(("done", None))

    def on_enter(self, e=None):
        if self.busy:
            return "break"
        line = self.entry.get().strip()
        self.entry.delete(0, "end")
        self.submit(line)
        return "break"

    def on_up(self, e=None):
        if self.history and self.hist_i > 0:
            self.hist_i -= 1
            self.entry.delete(0, "end")
            self.entry.insert(0, self.history[self.hist_i])
        return "break"

    def on_down(self, e=None):
        self.entry.delete(0, "end")
        if self.hist_i < len(self.history) - 1:
            self.hist_i += 1
            self.entry.insert(0, self.history[self.hist_i])
        else:
            self.hist_i = len(self.history)
        return "break"

    def on_tab(self, e=None):
        if self.busy:
            return "break"
        line = self.entry.get()
        head, matches = self.shell.completions(line)
        if not matches:
            return "break"
        if len(matches) == 1:
            new = head + matches[0] + ("" if matches[0].endswith("/") else " ")
        else:
            new = head + os.path.commonprefix(matches)
            if new == line:
                self.render(self.shell.prompt() + line + "\n" + "  ".join(matches) + "\n")
        self.entry.delete(0, "end")
        self.entry.insert(0, new)
        self.entry.icursor("end")
        return "break"

    def on_copy(self, e=None):
        try:
            if self.text.tag_ranges("sel"):
                self.dsk.root.clipboard_clear()
                self.dsk.root.clipboard_append(self.text.get("sel.first", "sel.last"))
                return "break"
        except tk.TclError:
            pass
        return None


# ---------------------------------------------------------------- Files app
class FilesApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win, self.vfs = dsk, win, dsk.vfs
        home = f"/home/{dsk.user}"
        self.path = arg if arg and self.vfs.is_dir(arg) else home
        b = win.body
        bar = tk.Frame(b)
        bar.pack(side="top", fill="x", padx=6, pady=6)
        for text, cmd in (("Up", self.go_up), ("Home", lambda: self.goto(home)), ("New file", self.new_file),
                          ("New folder", self.new_folder), ("Delete", self.delete)):
            tk.Button(bar, text=text, command=cmd, padx=8, pady=3, font=dsk.f_ui).pack(side="left", padx=(0, 4))
        self.addr = tk.Entry(b, font=dsk.f_ui)
        self.addr.pack(side="top", fill="x", padx=6, pady=(0, 6), ipady=4)
        self.addr.bind("<Return>", lambda e: self.goto(self.addr.get().strip()))
        self.status = tk.Label(b, anchor="w", padx=8, pady=3, font=(UI_FONT, 9))
        self.status._role = "dim"
        self.status.pack(side="bottom", fill="x")
        wrap = tk.Frame(b)
        wrap.pack(side="top", fill="both", expand=True, padx=6, pady=(0, 2))
        self.tree = ttk.Treeview(wrap, columns=("size",), style="CO.Treeview", selectmode="browse")
        self.tree.heading("#0", text="Name", anchor="w")
        self.tree.heading("size", text="Size", anchor="e")
        self.tree.column("#0", width=380, stretch=True)
        self.tree.column("size", width=90, anchor="e", stretch=False)
        sb = tk.Scrollbar(wrap, command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.bind("<Double-Button-1>", lambda e: self.open_selected())
        self.tree.bind("<Return>", lambda e: self.open_selected())
        self.tree.bind("<BackSpace>", lambda e: self.go_up())
        self.tree.bind("<Delete>", lambda e: self.delete())
        self.tree.bind("<F2>", lambda e: self.rename())
        for seq in ("<Button-3>", "<Button-2>", "<Control-Button-1>"):
            self.tree.bind(seq, self.context)
        self.refresh()

    def on_focus(self):
        self.tree.focus_set()

    def restyle(self):
        pass

    def goto(self, p):
        p = self.vfs.resolve(self.path, p or "/")
        if self.vfs.is_dir(p):
            self.path = p
            self.refresh()
        else:
            self.status.configure(text=f"'{p}' is not a folder")

    def go_up(self):
        self.goto(posixpath.dirname(self.path) or "/")

    def refresh(self):
        if not self.vfs.is_dir(self.path):
            self.path = "/"
        self.addr.delete(0, "end")
        self.addr.insert(0, self.path)
        self.tree.delete(*self.tree.get_children())
        names = self.vfs.children(self.path)
        names.sort(key=lambda n: (not self.vfs.is_dir(posixpath.join(self.path, n)), n.lower()))
        for n in names:
            full = posixpath.join(self.path, n)
            isdir = self.vfs.is_dir(full)
            size = "" if isdir else self.fmt(len(self.vfs.fs[full]))
            self.tree.insert("", "end", iid=full, text=" " + n, image=self.dsk.icons["dir" if isdir else "file"],
                             values=(size,))
        self.win.set_title(f"Files - {self.path}")
        self.status.configure(text=f"{len(names)} item(s)")

    @staticmethod
    def fmt(n):
        return f"{n} B" if n < 1024 else f"{n / 1024:.1f} KB"

    def selected(self):
        sel = self.tree.selection()
        return sel[0] if sel else None

    def open_selected(self):
        p = self.selected()
        if not p:
            return
        if self.vfs.is_dir(p):
            self.goto(p)
        else:
            self.dsk.open_editor(p)

    def context(self, e):
        row = self.tree.identify_row(e.y)
        if row:
            self.tree.selection_set(row)
        m = tk.Menu(self.tree, tearoff=0)
        th = self.dsk.theme
        m.configure(bg=th["panel"], fg=th["panelfg"], activebackground=th["sel"], activeforeground=th["panelfg"])
        m.add_command(label="Open", command=self.open_selected)
        m.add_command(label="Rename", command=self.rename)
        m.add_command(label="Delete", command=self.delete)
        m.add_separator()
        m.add_command(label="New file...", command=self.new_file)
        m.add_command(label="New folder...", command=self.new_folder)
        m.add_command(label="Refresh", command=self.refresh)
        m.tk_popup(e.x_root, e.y_root)

    def ask_name(self, title, initial=""):
        name = simpledialog.askstring(title, "Name:", initialvalue=initial, parent=self.dsk.root)
        if not name:
            return None
        name = name.strip()
        if not name or "/" in name or name in (".", ".."):
            messagebox.showerror("Invalid name", "Names can't be empty or contain '/'.", parent=self.dsk.root)
            return None
        if posixpath.join(self.path, name) in self.vfs.fs and name != initial:
            messagebox.showerror("Exists", f"'{name}' already exists.", parent=self.dsk.root)
            return None
        return name

    def new_file(self):
        n = self.ask_name("New file")
        if n:
            self.vfs.fs[posixpath.join(self.path, n)] = ""
            self.done()

    def new_folder(self):
        n = self.ask_name("New folder")
        if n:
            self.vfs.fs[posixpath.join(self.path, n)] = None
            self.done()

    def rename(self):
        p = self.selected()
        if not p:
            return
        old = posixpath.basename(p)
        n = self.ask_name("Rename", old)
        if n and n != old:
            new = posixpath.join(self.path, n)
            for k in self.vfs.under(p):
                self.vfs.fs[new + k[len(p):]] = self.vfs.fs.pop(k)
            self.done()

    def delete(self):
        p = self.selected()
        if not p:
            return
        if messagebox.askyesno("Delete", f"Delete '{posixpath.basename(p)}'?", parent=self.dsk.root):
            for k in self.vfs.under(p):
                self.vfs.fs.pop(k, None)
            self.done()

    def done(self):
        self.vfs.save()
        self.dsk.fs_changed()


# ---------------------------------------------------------------- Editor app
class EditorApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win, self.vfs = dsk, win, dsk.vfs
        self.path = arg
        self.dirty = False
        self._job = None
        b = win.body
        bar = tk.Frame(b)
        bar.pack(side="top", fill="x", padx=6, pady=6)
        tk.Button(bar, text="Save", command=self.save, padx=10, pady=3, font=dsk.f_ui).pack(side="left", padx=(0, 4))
        tk.Button(bar, text="Save as", command=self.save_as, padx=10, pady=3, font=dsk.f_ui).pack(side="left", padx=(0, 4))
        self.run_btn = tk.Button(bar, text="Run  >", command=self.run, padx=10, pady=3, font=dsk.f_ui)
        self.run_btn._role = "accent_btn"
        self.run_btn.pack(side="left", padx=(0, 4))
        self.status = tk.Label(b, anchor="w", padx=8, pady=3, font=(UI_FONT, 9))
        self.status._role = "dim"
        self.status.pack(side="bottom", fill="x")
        mid = tk.Frame(b)
        mid.pack(side="top", fill="both", expand=True)
        self.gutter = tk.Text(mid, width=5, bd=0, highlightthickness=0, padx=4, pady=6, state="disabled",
                              cursor="arrow", takefocus=0, wrap="none")
        self.gutter._role = "skip"
        self.gutter.tag_configure("r", justify="right")
        self.vsb = tk.Scrollbar(mid, command=self._yview)
        self.text = tk.Text(mid, undo=True, wrap="none", bd=0, highlightthickness=0, padx=8, pady=6,
                            yscrollcommand=self._on_yscroll)
        self.hsb = tk.Scrollbar(b, orient="horizontal", command=self.text.xview)
        self.text.configure(xscrollcommand=self.hsb.set)
        self.hsb.pack(side="bottom", fill="x", before=self.status)
        self.vsb.pack(side="right", fill="y")
        self.gutter.pack(side="left", fill="y")
        self.text.pack(side="left", fill="both", expand=True)
        for tg in ("kw", "num", "def", "str", "com"):
            self.text.tag_configure(tg)
        self.text.bind("<<Modified>>", self.on_modified)
        self.text.bind("<KeyRelease>", lambda e: self.update_status())
        self.text.bind("<ButtonRelease-1>", lambda e: self.update_status())
        self.text.bind("<Control-s>", lambda e: (self.save(), "break")[1])
        self.text.bind("<Tab>", lambda e: (self.text.insert("insert", "    "), "break")[1])
        self.apply_font()
        if path_ok(self.vfs, self.path):
            self.text.insert("1.0", self.vfs.fs[self.path])
        self.text.edit_reset()
        self.text.edit_modified(False)
        self.after_change()
        self.update_title()

    def on_focus(self):
        self.text.focus_set()

    def apply_font(self):
        f = (MONO_FONT, self.dsk.font_size)
        self.text.configure(font=f)
        self.gutter.configure(font=f)
        self.after_change()

    def restyle(self):
        th = self.dsk.theme
        self.gutter.configure(bg=mix(th["field"], th["panel"], .5), fg=mix(th["panelfg"], th["panel"], .45))
        pal = th["pal"]
        self.text.tag_configure("kw", foreground=pal["34"])
        self.text.tag_configure("num", foreground=pal["33"])
        self.text.tag_configure("def", foreground=pal["36"])
        self.text.tag_configure("str", foreground=pal["32"])
        self.text.tag_configure("com", foreground=mix(th["panelfg"], th["field"], .55))
        self.apply_font()

    def _yview(self, *a):
        self.text.yview(*a)
        self.gutter.yview(*a)

    def _on_yscroll(self, first, last):
        self.vsb.set(first, last)
        self.gutter.yview_moveto(first)

    def is_py(self):
        return bool(self.path) and self.path.endswith(".py")

    def on_modified(self, e=None):
        if self.text.edit_modified():
            self.dirty = True
            self.text.edit_modified(False)
            self.update_title()
            if self._job:
                self.dsk.root.after_cancel(self._job)
            self._job = self.dsk.root.after(180, self.after_change)

    def after_change(self):
        self._job = None
        if not self.win.alive:
            return
        n = int(self.text.index("end-1c").split(".")[0])
        self.gutter.configure(state="normal")
        self.gutter.delete("1.0", "end")
        self.gutter.insert("1.0", "\n".join(str(i) for i in range(1, n + 1)), "r")
        self.gutter.configure(state="disabled")
        self.gutter.yview_moveto(self.text.yview()[0])
        self.highlight()
        self.update_status()

    def highlight(self):
        for tg in ("kw", "num", "def", "str", "com"):
            self.text.tag_remove(tg, "1.0", "end")
        if not self.is_py():
            return
        src = self.text.get("1.0", "end-1c")
        if len(src) > 200000:
            return
        rules = (("kw", r"\b(?:%s)\b" % "|".join(PY_KEYWORDS)), ("num", r"\b\d+(?:\.\d+)?\b"),
                 ("def", r"(?<=def )\w+|(?<=class )\w+"),
                 ("str", r"(\"\"\"|''')[\s\S]*?\1|\"[^\"\n]*\"|'[^'\n]*'"), ("com", r"#[^\n]*"))
        for tg, rx in rules:
            for m in re.finditer(rx, src):
                self.text.tag_add(tg, f"1.0+{m.start()}c", f"1.0+{m.end()}c")
        self.text.tag_raise("str")
        self.text.tag_raise("com")

    def update_status(self):
        ln, col = self.text.index("insert").split(".")
        self.status.configure(text=f"Ln {ln}, Col {int(col) + 1}    {'Python' if self.is_py() else 'Text'}"
                                   f"    {'unsaved changes' if self.dirty else 'saved'}")
        if self.is_py():
            self.run_btn.pack(side="left", padx=(0, 4))
        else:
            self.run_btn.pack_forget()

    def update_title(self):
        name = posixpath.basename(self.path) if self.path else "untitled"
        self.win.set_title(f"{name}{'*' if self.dirty else ''} - Editor")

    def save(self):
        if not self.path:
            return self.save_as()
        self.vfs.fs[self.path] = self.text.get("1.0", "end-1c")
        self.vfs.save()
        self.dirty = False
        self.update_title()
        self.update_status()
        self.dsk.fs_changed()
        return True

    def save_as(self):
        start = self.path or f"/home/{self.dsk.user}/untitled.txt"
        p = simpledialog.askstring("Save as", "File path:", initialvalue=start, parent=self.dsk.root)
        if not p:
            return False
        p = self.vfs.resolve(f"/home/{self.dsk.user}", p.strip())
        if self.vfs.is_dir(p) or not self.vfs.is_dir(posixpath.dirname(p)):
            messagebox.showerror("Can't save", f"'{p}' is not a valid file path.", parent=self.dsk.root)
            return False
        self.path = p
        ok = self.save()
        self.after_change()
        return ok

    def run(self):
        if not self.save():
            return
        self.dsk.run_in_terminal(f'python "{self.path}"')

    def on_close(self):
        if not self.dirty:
            return True
        name = posixpath.basename(self.path) if self.path else "untitled"
        r = messagebox.askyesnocancel("Unsaved changes", f"Save changes to {name}?", parent=self.dsk.root)
        if r is None:
            return False
        if r and not self.save():
            return False
        return True


def path_ok(vfs, p):
    return bool(p) and vfs.is_file(p)


# ---------------------------------------------------------------- Claude chat app
class ClaudeApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win = dsk, win
        self.messages = []
        self.waiting = False
        b = win.body
        top = tk.Frame(b)
        top.pack(side="top", fill="x", padx=8, pady=8)
        self.title_lbl = tk.Label(top, text="Chat with Claude", font=dsk.f_bold)
        self.title_lbl.pack(side="left")
        tk.Button(top, text="New chat", command=self.new_chat, padx=8, pady=2, font=dsk.f_ui).pack(side="right")
        bottom = tk.Frame(b)
        bottom.pack(side="bottom", fill="x", padx=8, pady=8)
        self.send_btn = tk.Button(bottom, text="Send", command=self.send, padx=14, pady=8, font=dsk.f_bold)
        self.send_btn._role = "accent_btn"
        self.send_btn.pack(side="right", padx=(8, 0), fill="y")
        self.inp = tk.Text(bottom, height=3, width=10, wrap="word", font=(UI_FONT, 11), padx=8, pady=6)
        self.inp.pack(side="left", fill="x", expand=True)
        self.inp.bind("<Return>", self.on_return)
        wrap = tk.Frame(b)
        wrap.pack(side="top", fill="both", expand=True, padx=8)
        self.log = tk.Text(wrap, wrap="word", state="disabled", font=(UI_FONT, 11), padx=10, pady=8, cursor="arrow",
                           spacing3=6)
        sb = tk.Scrollbar(wrap, command=self.log.yview)
        self.log.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.log.pack(side="left", fill="both", expand=True)
        self.restyle()
        self.say("Claude", "Hi! Ask me anything. (You need an API key: open Settings and paste it in, "
                           "or set the ANTHROPIC_API_KEY environment variable.)")

    def on_focus(self):
        self.inp.focus_set()

    def restyle(self):
        th = self.dsk.theme
        self.log.tag_configure("you", foreground=th["accent"], font=(UI_FONT, 10, "bold"))
        self.log.tag_configure("claude", foreground="#d97757", font=(UI_FONT, 10, "bold"))
        self.log.tag_configure("dim", foreground=mix(th["panelfg"], th["field"], .5), font=(UI_FONT, 10, "italic"))
        self.log.tag_configure("err", foreground=th["pal"]["31"])

    def append(self, text, *tags):
        self.log.configure(state="normal")
        self.log.insert("end", text, tags)
        self.log.configure(state="disabled")
        self.log.see("end")

    def say(self, who, text, err=False):
        self.append(f"{who}\n", "you" if who == "You" else "claude")
        self.append(text.strip() + "\n\n", *(("err",) if err else ()))

    def new_chat(self):
        self.messages = []
        self.log.configure(state="normal")
        self.log.delete("1.0", "end")
        self.log.configure(state="disabled")
        self.say("Claude", "New conversation started.")

    def on_return(self, e):
        if e.state & 0x1:  # Shift+Enter = newline
            return None
        self.send()
        return "break"

    def send(self):
        q = self.inp.get("1.0", "end").strip()
        if not q or self.waiting:
            return
        self.inp.delete("1.0", "end")
        self.say("You", q)
        self.messages.append({"role": "user", "content": q})
        msgs = self.messages[-19:]
        if msgs[0]["role"] != "user":
            msgs = msgs[1:]
        self.waiting = True
        self.append("Claude is thinking...\n", "dim", "think")
        threading.Thread(target=lambda: self.dsk.call(self.got, *ask_claude(msgs)), daemon=True).start()

    def got(self, ok, reply):
        self.waiting = False
        if not self.win.alive:
            return
        self.log.configure(state="normal")
        r = self.log.tag_ranges("think")
        if r:
            self.log.delete(r[0], r[1])
        self.log.configure(state="disabled")
        if ok:
            self.messages.append({"role": "assistant", "content": reply})
            self.say("Claude", reply)
        else:
            self.messages.pop()
            self.say("Claude", reply, err=True)


# ---------------------------------------------------------------- System monitor app
class MonitorApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win = dsk, win
        b = win.body
        total, used = get_ram()
        info = [f"CPU:  {get_cpu_name()}  ({os.cpu_count()} threads)",
                f"OS:   {platform.system()} {platform.release()}  ({platform.machine()})",
                f"RAM:  {total} MiB total" if total else "RAM:  unknown",
                f"Python {platform.python_version()}   ClaudeOS {VERSION}"]
        box = tk.Frame(b)
        box.pack(side="top", fill="x", padx=12, pady=(10, 4))
        for line in info:
            tk.Label(box, text=line, anchor="w", font=(MONO_FONT, 10)).pack(fill="x")
        self.cpu_cv = tk.Canvas(b, height=130, highlightthickness=0)
        self.cpu_cv.pack(side="top", fill="both", expand=True, padx=12, pady=(8, 4))
        self.ram_cv = tk.Canvas(b, height=130, highlightthickness=0)
        self.ram_cv.pack(side="top", fill="both", expand=True, padx=12, pady=4)
        self.disk_cv = tk.Canvas(b, height=38, highlightthickness=0)
        self.disk_cv.pack(side="top", fill="x", padx=12, pady=(4, 12))
        dsk.root.after(100, self.tick)

    def restyle(self):
        self.draw()

    def tick(self):
        if not self.win.alive:
            return
        self.draw()
        self.dsk.root.after(1000, self.tick)

    def graph(self, cv, hist, color, title, unit_fmt):
        th = self.dsk.theme
        cv.configure(bg=th["field"])
        cv.delete("all")
        w, h = max(cv.winfo_width(), 50), max(cv.winfo_height(), 50)
        for frac in (.25, .5, .75):
            cv.create_line(0, h * frac, w, h * frac, fill=th["border"])
        vals = [v for v in hist if v is not None]
        cv.create_text(10, 8, anchor="nw", text=title, fill=th["panelfg"], font=(UI_FONT, 10, "bold"))
        if not vals:
            cv.create_text(w - 10, 8, anchor="ne", text="n/a (pip install psutil)", fill=th["panelfg"], font=(UI_FONT, 10))
            return
        step = (w - 2) / 59.0
        n = len(hist)
        pts = []
        for i, v in enumerate(hist):
            if v is None:
                continue
            pts += [w - 1 - (n - 1 - i) * step, h - 2 - (h - 28) * v / 100.0]
        if len(pts) >= 4:
            cv.create_polygon(pts + [pts[-2], h, pts[0], h], fill=mix(th["field"], color, .28), outline="")
            cv.create_line(*pts, fill=color, width=2)
        cv.create_text(w - 10, 8, anchor="ne", text=unit_fmt(vals[-1]), fill=color, font=(UI_FONT, 10, "bold"))

    def draw(self):
        th, d = self.dsk.theme, self.dsk
        self.graph(self.cpu_cv, d.cpu_hist, th["accent"], "CPU", lambda v: f"{v:.0f} %")
        total, _ = get_ram()
        self.graph(self.ram_cv, d.ram_hist, th["pal"]["32"], "Memory",
                   lambda v: f"{v:.0f} %" + (f"   ({v * total / 100 / 1024:.1f} / {total / 1024:.1f} GB)" if total else ""))
        cv = self.disk_cv
        cv.configure(bg=th["panel"])
        cv.delete("all")
        try:
            root, t, u, f = disk_usage()
            w = max(cv.winfo_width(), 50)
            cv.create_rectangle(0, 18, w - 1, 32, fill=th["field"], outline=th["border"])
            cv.create_rectangle(0, 18, (w - 1) * u / t, 32, fill=th["pal"]["33"], outline="")
            cv.create_text(2, 2, anchor="nw", fill=th["panelfg"], font=(UI_FONT, 9),
                           text=f"Disk: {u / 2**30:.0f} of {t / 2**30:.0f} GB used")
        except Exception:
            pass


# ---------------------------------------------------------------- Calculator app
class CalcApp:
    LAYOUT = [["C", "<", "(", ")"], ["7", "8", "9", "/"], ["4", "5", "6", "*"], ["1", "2", "3", "-"],
              ["0", ".", "^", "+"]]

    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win = dsk, win
        b = win.body
        self.var = tk.StringVar()
        self.entry = tk.Entry(b, textvariable=self.var, justify="right", font=(MONO_FONT, 20), bd=0)
        self.entry.pack(side="top", fill="x", padx=10, pady=(12, 2), ipady=10)
        self.result = tk.Label(b, text="", anchor="e", font=(MONO_FONT, 12), padx=12)
        self.result._role = "dim"
        self.result.pack(side="top", fill="x")
        grid = tk.Frame(b)
        grid.pack(side="top", fill="both", expand=True, padx=10, pady=10)
        for r, row in enumerate(self.LAYOUT):
            grid.rowconfigure(r, weight=1)
            for c, key in enumerate(row):
                grid.columnconfigure(c, weight=1)
                tk.Button(grid, text=key, font=(UI_FONT, 14), command=lambda k=key: self.press(k)).grid(
                    row=r, column=c, sticky="nsew", padx=2, pady=2)
        eq = tk.Button(grid, text="=", font=(UI_FONT, 16, "bold"), command=self.evaluate)
        eq._role = "accent_btn"
        grid.rowconfigure(len(self.LAYOUT), weight=1)
        eq.grid(row=len(self.LAYOUT), column=0, columnspan=4, sticky="nsew", padx=2, pady=2)
        self.entry.bind("<Return>", lambda e: (self.evaluate(), "break")[1])
        self.entry.bind("<KeyRelease>", lambda e: self.preview())

    def on_focus(self):
        self.entry.focus_set()

    def press(self, k):
        if k == "C":
            self.var.set("")
        elif k == "<":
            self.var.set(self.var.get()[:-1])
        else:
            self.var.set(self.var.get() + k)
        self.entry.icursor("end")
        self.preview()

    def compute(self):
        expr = self.var.get().replace("^", "**").strip()
        if not expr:
            return None
        try:
            r = safe_eval(expr)
            return int(r) if isinstance(r, float) and r.is_integer() and abs(r) < 1e15 else r
        except Exception:
            return None

    def preview(self):
        r = self.compute()
        self.result.configure(text="" if r is None else f"= {r}")

    def evaluate(self):
        r = self.compute()
        if r is None:
            self.result.configure(text="error")
        else:
            self.var.set(str(r))
            self.result.configure(text="")
            self.entry.icursor("end")


# ---------------------------------------------------------------- Settings app
class SettingsApp:
    def __init__(self, dsk, win, arg=None):
        self.dsk, self.win = dsk, win
        self.cards = {}
        b = win.body
        pad = tk.Frame(b)
        pad.pack(fill="both", expand=True, padx=16, pady=12)

        def head(text):
            tk.Label(pad, text=text, anchor="w", font=dsk.f_bold).pack(fill="x", pady=(10, 4))

        head("Appearance")
        row = tk.Frame(pad)
        row.pack(fill="x")
        for name in THEMES:
            cell = tk.Frame(row)
            cell.pack(side="left", padx=(0, 10))
            cv = tk.Canvas(cell, width=92, height=60, highlightthickness=2, cursor="hand2")
            cv._role = "skip"
            cv.pack()
            lbl = tk.Label(cell, text=name.capitalize(), font=(UI_FONT, 9))
            lbl.pack()
            for wdg in (cv, lbl):
                wdg.bind("<Button-1>", lambda e, n=name: dsk.set_theme(n))
            self.cards[name] = cv

        head("Text size (terminal & editor)")
        self.scale = tk.Scale(pad, from_=8, to=22, orient="horizontal", length=240)
        self.scale.set(dsk.font_size)
        self.scale.configure(command=lambda v: dsk.set_font_size(int(float(v))))
        self.scale.pack(anchor="w")

        head("Claude API key")
        krow = tk.Frame(pad)
        krow.pack(fill="x")
        self.key = tk.Entry(krow, show="•", font=dsk.f_ui)
        self.key.pack(side="left", fill="x", expand=True, ipady=4)
        if os.environ.get("ANTHROPIC_API_KEY"):
            self.key.insert(0, os.environ["ANTHROPIC_API_KEY"])
        tk.Button(krow, text="Apply", command=self.apply_key, padx=12, pady=3, font=dsk.f_ui).pack(side="left", padx=(8, 0))
        self.key_status = tk.Label(pad, anchor="w", justify="left", wraplength=440, font=(UI_FONT, 9),
                                   text="Used by the Claude app and the 'ask' command. Kept in memory only - not saved to disk.")
        self.key_status._role = "dim"
        self.key_status.pack(fill="x", pady=(4, 0))

        head("About this system")
        total, _ = get_ram()
        for line in (f"{dsk.user}@{dsk.host}   -   ClaudeOS {VERSION}",
                     f"{get_cpu_name()}",
                     f"{platform.system()} {platform.release()}   Python {platform.python_version()}",
                     f"{total} MiB RAM" if total else ""):
            if line:
                tk.Label(pad, text=line, anchor="w", font=(UI_FONT, 9)).pack(fill="x")
        self.restyle()

    def apply_key(self):
        k = self.key.get().strip()
        if k:
            os.environ["ANTHROPIC_API_KEY"] = k
            self.key_status.configure(text="Key applied for this session.")
        else:
            os.environ.pop("ANTHROPIC_API_KEY", None)
            self.key_status.configure(text="Key cleared.")

    def restyle(self):
        for name, cv in self.cards.items():
            t = THEMES[name]
            cv.delete("all")
            cv.configure(bg=t["wall2"], highlightbackground=self.dsk.theme["accent"] if name == self.dsk.theme_name
                         else self.dsk.theme["border"], highlightthickness=2)
            cv.create_rectangle(0, 0, 100, 30, fill=t["wall1"], outline="")
            cv.create_rectangle(10, 12, 62, 44, fill=t["panel"], outline=t["accent"])
            cv.create_rectangle(10, 12, 62, 20, fill=t["title"], outline="")
            cv.create_text(14, 32, anchor="w", text=">_", fill=t["pal"]["32"], font=("Courier", 8, "bold"))
            cv.create_rectangle(0, 52, 100, 60, fill=t["title"], outline="")


# ---------------------------------------------------------------- the desktop
class Desktop:
    TASKBAR_H = 42

    def __init__(self, root, splash=True):
        global UI
        self.root = root
        self.user = clean_user(getpass.getuser())
        self.host = "claudeos"
        self.vfs = VFS(self.user)
        self.calls = queue.Queue()
        self.windows, self.stack = [], []
        self.active = None
        self.menu = None
        self.task_btns = {}
        self.pos_i = 0
        self.cpu_hist, self.ram_hist = deque(maxlen=60), deque(maxlen=60)
        self.f_ui = (UI_FONT, 10)
        self.f_bold = (UI_FONT, 10, "bold")
        saved = (self.vfs.fs.get("/etc/theme") or "").strip()
        self.theme_name = saved if saved in THEMES else "dark"
        self.theme = THEMES[self.theme_name]
        try:
            self.font_size = max(8, min(22, int((self.vfs.fs.get("/etc/fontsize") or "11").strip())))
        except ValueError:
            self.font_size = 11
        self.icons = make_file_icons()
        UI = UIBridge(self)

        root.title("ClaudeOS")
        root.configure(bg="#000000")
        self.taskbar = tk.Frame(root, height=self.TASKBAR_H)
        self.taskbar.pack(side="bottom", fill="x")
        self.taskbar.pack_propagate(False)
        self.desk = tk.Canvas(root, highlightthickness=0, bd=0)
        self.desk.pack(side="top", fill="both", expand=True)
        self.build_taskbar()
        self._conf = None
        self.desk.bind("<Configure>", self.on_desk_conf)
        self.desk.bind("<Button-1>", self.on_desk_click)
        root.bind("<F11>", lambda e: root.attributes("-fullscreen", not root.attributes("-fullscreen")))
        root.bind_all("<Control-Alt-t>", lambda e: self.launch("terminal"))
        for seq in ("<Control-equal>", "<Control-plus>", "<Control-KP_Add>"):
            root.bind_all(seq, lambda e: self.set_font_size(self.font_size + 1))
        for seq in ("<Control-minus>", "<Control-KP_Subtract>"):
            root.bind_all(seq, lambda e: self.set_font_size(self.font_size - 1))
        root.protocol("WM_DELETE_WINDOW", self.shutdown)
        self.apply_ttk()
        self.apply_theme_chrome()
        root.after(30, self.pump)
        root.after(300, self.tick)
        if splash:
            root.after(50, self.run_splash)
        else:
            root.after(100, lambda: self.launch("terminal"))

    # ----- thread-safe calls -----
    def call(self, fn, *args):
        self.calls.put((fn, args))

    def pump(self):
        try:
            while True:
                fn, args = self.calls.get_nowait()
                try:
                    fn(*args)
                except Exception:
                    traceback.print_exc(file=sys.__stderr__)
        except queue.Empty:
            pass
        self.root.after(30, self.pump)

    # ----- splash -----
    def run_splash(self):
        sp = tk.Canvas(self.root, bg="#000000", highlightthickness=0)
        sp.place(x=0, y=0, relwidth=1, relheight=1)
        sp.lift()
        steps = ["Loading kernel", "Mounting virtual filesystem", "Starting window manager", "Waking up Claude"]
        n = len(steps) * 8

        def frame(i=0):
            sp.delete("all")
            w, h = max(sp.winfo_width(), 400), max(sp.winfo_height(), 300)
            acc = self.theme["accent"]
            sp.create_text(w / 2, h / 2 - 40, text="ClaudeOS", fill="#ffffff", font=(UI_FONT, 40, "bold"))
            sp.create_text(w / 2, h / 2 + 4, text=f"version {VERSION}", fill="#7a8394", font=(UI_FONT, 11))
            sp.create_rectangle(w / 2 - 150, h / 2 + 50, w / 2 + 150, h / 2 + 58, outline="#303642")
            sp.create_rectangle(w / 2 - 150, h / 2 + 50, w / 2 - 150 + 300 * i / n, h / 2 + 58, fill=acc, outline="")
            sp.create_text(w / 2, h / 2 + 80, text=steps[min(i * len(steps) // n, len(steps) - 1)] + "...",
                           fill="#7a8394", font=(UI_FONT, 10))
            if i < n:
                self.root.after(45, lambda: frame(i + 1))
            else:
                sp.destroy()
                self.launch("terminal")
        frame()

    # ----- wallpaper & icons -----
    def on_desk_conf(self, e=None):
        if self._conf:
            self.root.after_cancel(self._conf)
        self._conf = self.root.after(60, self.redraw_desktop)

    def redraw_desktop(self):
        self._conf = None
        self.draw_wallpaper()
        self.draw_icons()
        for w in self.windows:
            if w.maxed and not w.minimized:
                w.fit()

    def draw_wallpaper(self):
        d, th = self.desk, self.theme
        d.delete("wall")
        w, h = max(d.winfo_width(), 2), max(d.winfo_height(), 2)
        step = 4
        for y in range(0, h, step):
            d.create_rectangle(0, y, w, y + step, fill=mix(th["wall1"], th["wall2"], y / h), outline="", tags="wall")
        glow = mix(th["wall2"], th["accent"], .14)
        d.create_oval(w * .45, h * .05, w * 1.15, h * 1.25, fill=glow, outline="", tags="wall")
        d.create_oval(-w * .2, h * .55, w * .35, h * 1.3, fill=mix(th["wall2"], th["accent"], .08), outline="", tags="wall")
        d.create_text(w - 28, h - 24, anchor="se", text="ClaudeOS", fill=mix(th["wall2"], th["accent"], .35),
                      font=(UI_FONT, 30, "bold"), tags="wall")
        d.tag_lower("wall")

    def draw_icons(self):
        d, th = self.desk, self.theme
        d.delete("icon")
        d.delete("selbox")
        for i, (kind, label) in enumerate(APPS):
            x, y = 22, 16 + i * 92
            tag = f"ic_{kind}"
            draw_icon(d, kind, x + 14, y, 46, ("icon", tag), th)
            d.create_text(x + 37, y + 58, text=label, fill=th["iconfg"], font=self.f_ui, tags=("icon", tag))
            d.tag_bind(tag, "<Double-Button-1>", lambda e, k=kind: self.launch(k))
            d.tag_bind(tag, "<Button-1>", lambda e, t=tag: self.select_icon(t))

    def select_icon(self, tag):
        self.close_menu()
        self.desk.delete("selbox")
        bb = self.desk.bbox(tag)
        if bb:
            self.desk.create_rectangle(bb[0] - 6, bb[1] - 4, bb[2] + 6, bb[3] + 4, outline=self.theme["accent"],
                                       width=1, tags="selbox")

    def on_desk_click(self, e):
        cur = self.desk.find_withtag("current")
        if cur and "icon" in self.desk.gettags(cur[0]):
            return
        self.desk.delete("selbox")
        self.close_menu()

    # ----- taskbar & start menu -----
    def build_taskbar(self):
        tb = self.taskbar
        self.start = tk.Label(tb, text="  ◆  ClaudeOS  ", font=self.f_bold, cursor="hand2")
        self.start.pack(side="left", fill="y")
        self.start.bind("<Button-1>", lambda e: self.toggle_menu())
        self.tasks = tk.Frame(tb)
        self.tasks.pack(side="left", fill="both", expand=True, padx=6)
        self.tray = tk.Label(tb, text="", font=(UI_FONT, 9), padx=12)
        self.tray.pack(side="right", fill="y")

    def refresh_taskbar(self):
        th = self.theme
        for b in self.task_btns.values():
            b.destroy()
        self.task_btns = {}
        for w in self.windows:
            act = (w is self.active and not w.minimized)
            title = w.title if len(w.title) <= 22 else w.title[:20] + ".."
            b = tk.Label(self.tasks, text=f"  {title}  ", font=self.f_ui, cursor="hand2",
                         bg=th["sel"] if act else th["btn"], fg=th["panelfg"] if not w.minimized else
                         mix(th["panelfg"], th["btn"], .5))
            b.pack(side="left", fill="y", padx=(0, 4), pady=5)
            b.bind("<Button-1>", lambda e, win=w: self.taskbar_click(win))
            self.task_btns[w] = b

    def taskbar_click(self, win):
        if win.minimized:
            win.restore()
        elif self.active is win:
            win.minimize()
        else:
            self.focus(win)

    def toggle_menu(self):
        if self.menu:
            self.close_menu()
            return
        th = self.theme
        m = tk.Frame(self.root, bg=th["panel"], highlightthickness=1, highlightbackground=th["accent"])
        tk.Label(m, text=f"  {self.user}@{self.host}", anchor="w", bg=th["title"], fg=th["titlefg"],
                 font=self.f_bold, pady=12).pack(fill="x")
        for kind, label in APPS:
            self.menu_row(m, label, kind, lambda k=kind: self.launch(k))
        tk.Frame(m, height=1, bg=th["border"]).pack(fill="x", pady=4)
        self.menu_row(m, "Shut down", None, self.shutdown)
        m.place(x=0, rely=1.0, y=-self.TASKBAR_H, anchor="sw", width=240)
        m.lift()
        self.menu = m

    def menu_row(self, m, label, kind, cmd):
        th = self.theme
        row = tk.Frame(m, bg=th["panel"], cursor="hand2")
        row.pack(fill="x")
        cv = tk.Canvas(row, width=34, height=34, bg=th["panel"], highlightthickness=0)
        cv.pack(side="left", padx=(10, 0), pady=2)
        if kind:
            draw_icon(cv, kind, 5, 5, 24, "i", th)
        else:
            cv.create_oval(9, 9, 25, 25, outline=th["pal"]["31"], width=2)
            cv.create_line(17, 6, 17, 16, fill=th["pal"]["31"], width=2)
        lb = tk.Label(row, text=label, anchor="w", bg=th["panel"], fg=th["panelfg"], font=self.f_ui, padx=10, pady=8)
        lb.pack(side="left", fill="x", expand=True)
        parts = (row, cv, lb)

        def paint(color):
            for p in parts:
                p.configure(bg=color)
        for p in parts:
            p.bind("<Enter>", lambda e: paint(th["sel"]))
            p.bind("<Leave>", lambda e: paint(th["panel"]))
            p.bind("<Button-1>", lambda e: (self.close_menu(), cmd()))

    def close_menu(self):
        if self.menu:
            self.menu.destroy()
            self.menu = None

    # ----- theme & fonts -----
    def apply_ttk(self):
        th = self.theme
        st = ttk.Style()
        try:
            st.theme_use("clam")
        except tk.TclError:
            pass
        st.configure("CO.Treeview", background=th["field"], foreground=th["panelfg"], fieldbackground=th["field"],
                     rowheight=24, borderwidth=0, font=self.f_ui, bordercolor=th["field"],
                     lightcolor=th["field"], darkcolor=th["field"])
        st.map("CO.Treeview", background=[("selected", th["sel"])], foreground=[("selected", th["panelfg"])])
        st.configure("CO.Treeview.Heading", background=th["title"], foreground=th["titlefg"], relief="flat",
                     font=self.f_bold)
        st.map("CO.Treeview.Heading", background=[("active", th["btn"])])

    def apply_theme_chrome(self):
        th = self.theme
        self.taskbar.configure(bg=th["title"])
        self.start.configure(bg=th["accent"], fg="#ffffff")
        self.tasks.configure(bg=th["title"])
        self.tray.configure(bg=th["title"], fg=th["titlefg"])
        self.redraw_desktop()
        self.refresh_taskbar()

    def set_theme(self, name):
        if name not in THEMES:
            return
        self.theme_name, self.theme = name, THEMES[name]
        self.vfs.fs["/etc/theme"] = name + "\n"
        self.vfs.save()
        self.close_menu()
        self.apply_ttk()
        self.apply_theme_chrome()
        for w in self.windows:
            w.restyle()

    def set_font_size(self, n):
        n = max(8, min(22, int(n)))
        if n == self.font_size:
            return
        self.font_size = n
        self.vfs.fs["/etc/fontsize"] = str(n) + "\n"
        for w in self.windows:
            if w.app is not None and hasattr(w.app, "apply_font"):
                w.app.apply_font()

    # ----- windows -----
    def next_pos(self):
        i = self.pos_i % 8
        self.pos_i += 1
        return 120 + i * 30, 30 + i * 30

    def launch(self, kind, arg=None):
        self.close_menu()
        if kind in ("settings", "monitor"):
            for w in self.windows:
                if w.kind == kind and w.alive:
                    self.focus(w)
                    return w.app
        classes = {"terminal": TerminalApp, "files": FilesApp, "editor": EditorApp, "claude": ClaudeApp,
                   "monitor": MonitorApp, "calc": CalcApp, "settings": SettingsApp}
        w, h = APP_SIZE[kind]
        win = Win(self, dict(APPS)[kind], w, h, kind)
        self.windows.append(win)
        app = classes[kind](self, win, arg)
        win.finish(app)
        return app

    def open_editor(self, path):
        for w in self.windows:
            if w.kind == "editor" and w.alive and getattr(w.app, "path", None) == path:
                self.focus(w)
                return
        self.launch("editor", path)

    def run_in_terminal(self, cmd, tries=6):
        term = None
        for w in reversed(self.stack):
            if w.kind == "terminal" and w.alive:
                term = w.app
                break
        if term is None:
            term = self.launch("terminal")
        if not term.submit(cmd) and tries > 0:
            self.root.after(500, lambda: self.run_in_terminal(cmd, tries - 1))
        elif term.win.alive:
            self.focus(term.win)

    def activate(self, win):
        self.close_menu()
        if self.active is not win and win.alive and not win.minimized:
            self.focus(win)

    def focus(self, win):
        if win is None or not win.alive:
            return
        self.close_menu()
        if win.minimized:
            win.restore()
            return
        win.frame.lift()
        if win in self.stack:
            self.stack.remove(win)
        self.stack.append(win)
        self.active = win
        for w in self.windows:
            w.restyle_chrome()
        self.refresh_taskbar()
        if win.app is not None and hasattr(win.app, "on_focus"):
            win.app.on_focus()

    def window_hidden(self, win):
        if self.active is win:
            self.active = None
            for w in reversed(self.stack):
                if w is not win and w.alive and not w.minimized:
                    self.focus(w)
                    return
        for w in self.windows:
            w.restyle_chrome()
        self.refresh_taskbar()

    def window_closed(self, win):
        if win in self.windows:
            self.windows.remove(win)
        if win in self.stack:
            self.stack.remove(win)
        if self.active is win:
            self.active = None
            for w in reversed(self.stack):
                if w.alive and not w.minimized:
                    self.focus(w)
                    break
        for w in self.windows:
            w.restyle_chrome()
        self.refresh_taskbar()

    def fs_changed(self):
        for w in list(self.windows):
            if w.kind == "files" and w.alive:
                w.app.refresh()

    # ----- clock / stats -----
    def tick(self):
        cpu = get_cpu_percent()
        total, used = get_ram()
        self.cpu_hist.append(cpu)
        self.ram_hist.append((used * 100.0 / total) if total and used is not None else None)
        txt = ""
        if cpu is not None:
            txt += f"CPU {cpu:.0f}%    "
        if total and used is not None:
            txt += f"RAM {used / 1024:.1f}/{total / 1024:.0f} GB    "
        self.tray.configure(text=txt + time.strftime("%H:%M   %a %d %b"))
        self.root.after(1000, self.tick)

    def shutdown(self):
        global UI
        try:
            for w in list(self.windows):
                a = w.app
                if a is not None and hasattr(a, "on_close") and a.on_close() is False:
                    return
            self.vfs.save()
        finally:
            UI = None
        self.root.destroy()


def main_gui():
    global USE_COLOR
    USE_COLOR = True  # the terminal windows understand the color codes
    root = tk.Tk()
    root.geometry("1200x740")
    root.minsize(860, 540)
    # Skip the full-screen splash on startup; open the desktop and terminal directly.
    Desktop(root, splash=False)
    root.mainloop()


if __name__ == "__main__":
    if not isinstance(sys.stdout, ThreadStdout):
        sys.stdout = ThreadStdout(sys.stdout)
    if "--cli" in sys.argv or tk is None:
        if tk is None:
            print("tkinter not found (Linux: sudo apt install python3-tk) - using terminal mode.\n")
        main_terminal()
    else:
        main_gui()