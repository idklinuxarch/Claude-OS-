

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

try:
    import tkinter as tk
except ImportError:  # no tkinter -> terminal mode only
    tk = None

try:
    import psutil
except ImportError:  # optional
    psutil = None

VERSION = "0.2"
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
    "dark": dict(bg="#0c0c0c", fg="#cccccc", entry="#ffffff", bar="#1c1c1c", barfg="#9aa0a6",
                 pal={"31": "#ff5f56", "32": "#5af78e", "33": "#f3f99d", "34": "#57c7ff", "36": "#9aedfe"}),
    "matrix": dict(bg="#000000", fg="#00cc33", entry="#66ff66", bar="#031a07", barfg="#00aa2c",
                   pal={"31": "#ff5555", "32": "#33ff66", "33": "#99ff33", "34": "#00cc99", "36": "#66ffcc"}),
    "amber": dict(bg="#120a00", fg="#ffb000", entry="#ffd060", bar="#241400", barfg="#c88400",
                  pal={"31": "#ff6a3d", "32": "#ffd24a", "33": "#fff0a0", "34": "#ff9d2e", "36": "#ffc870"}),
    "light": dict(bg="#fafafa", fg="#222222", entry="#000000", bar="#e6e6e6", barfg="#555555",
                  pal={"31": "#c62828", "32": "#1b7f3b", "33": "#8a6d00", "34": "#0b57d0", "36": "#00796b"}),
}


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
        for k in self.fs:
            if k != p and k.startswith(prefix):
                rest = k[len(prefix):]
                if rest and "/" not in rest:
                    out.add(rest)
        return sorted(out)

    def under(self, p):
        """p and everything below it."""
        prefix = "/" if p == "/" else p + "/"
        return sorted(k for k in self.fs if k == p or k.startswith(prefix))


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
    "calc": ("calc 2^10 + sqrt(9)", "calculator (sin cos sqrt log pi e ...)"),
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
    "reboot": ("reboot", "restart ClaudeOS"),
    "exit": ("exit", "shut down (also: shutdown, logout, quit)"),
}


# ---------- the shell ----------
class Shell:
    def __init__(self, user, host):
        self.user = user
        self.host = host
        self.vfs = VFS(user)
        self.cwd = f"/home/{user}"
        self.history = []
        self.running = True
        self.stdin = None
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
            "exit": self.c_exit, "logout": self.c_exit, "shutdown": self.c_shutdown,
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
                self.run_cmd(parts)
            else:
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    self.run_cmd(parts)
                data = ANSI.sub("", buf.getvalue())
        self.stdin = None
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
            else:
                print(shown, end="  ")
        if not long and names:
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
            print(safe_eval(expr))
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
            print(f"alias: usage: alias name='command args'")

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
        self.running = False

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


# ======================= GUI (tkinter) =======================
class QueueWriter:
    """Replaces sys.stdout so everything the shell prints lands in the window."""
    def __init__(self, q):
        self.q = q

    def write(self, s):
        if s:
            self.q.put(("text", s))
        return len(s)

    def flush(self):
        pass

    def isatty(self):
        return True


class UIBridge:
    """Lets shell commands (running in a worker thread) ask the window to do things."""
    def __init__(self, q):
        self.q = q

    def edit(self, path):
        self.q.put(("edit", path))

    def theme(self, name):
        self.q.put(("theme", name))


class App:
    def __init__(self, root):
        global UI
        self.root = root
        root.title("ClaudeOS")
        root.geometry("940x600")
        root.minsize(480, 300)

        self.q = queue.Queue()
        UI = UIBridge(self.q)
        self.fg = None
        self.is_bold = False
        self.busy = True
        self.history = []
        self.hist_i = 0
        self.tags = set()
        self.size = 11
        self.family = {"win32": "Consolas", "darwin": "Menlo"}.get(sys.platform, "DejaVu Sans Mono")

        user = clean_user(getpass.getuser())
        self.shell = Shell(user, "claudeos")
        saved = self.shell.vfs.fs.get("/etc/theme")
        self.theme_name = saved.strip() if saved and saved.strip() in THEMES else "dark"
        self.theme = THEMES[self.theme_name]


        self.status = tk.Label(root, anchor="w", padx=8, pady=3)
        self.status.pack(side="top", fill="x")


        frame = tk.Frame(root)
        frame.pack(fill="both", expand=True)
        self.frame = frame
        self.text = tk.Text(frame, wrap="word", borderwidth=0, highlightthickness=0, padx=8, pady=8,
                            state="disabled", cursor="arrow")
        self.sb = tk.Scrollbar(frame, command=self.text.yview)
        self.text.configure(yscrollcommand=self.sb.set)
        self.sb.pack(side="right", fill="y")
        self.text.pack(side="left", fill="both", expand=True)


        self.row = tk.Frame(root)
        self.row.pack(fill="x")
        self.prompt_lbl = tk.Label(self.row, text="")
        self.prompt_lbl.pack(side="left", padx=(8, 0))
        self.entry = tk.Entry(self.row, borderwidth=0, highlightthickness=0)
        self.entry.pack(side="left", fill="x", expand=True, padx=6, pady=8)

        self.apply_fonts()
        self.apply_theme(self.theme_name, save=False)

        self.entry.bind("<Return>", self.on_enter)
        self.entry.bind("<Up>", self.on_up)
        self.entry.bind("<Down>", self.on_down)
        self.entry.bind("<Tab>", self.on_tab)
        self.entry.bind("<Control-l>", lambda e: self.clear())
        self.entry.bind("<Control-c>", self.on_copy)
        for seq in ("<Control-equal>", "<Control-plus>", "<Control-KP_Add>"):
            root.bind(seq, lambda e: self.zoom(1))
        for seq in ("<Control-minus>", "<Control-KP_Subtract>"):
            root.bind(seq, lambda e: self.zoom(-1))
        self.text.bind("<ButtonRelease-1>", self.on_text_click)
        self.entry.focus_set()

        self.old_stdout, self.old_stderr = sys.stdout, sys.stderr
        sys.stdout = sys.stderr = QueueWriter(self.q)

        root.protocol("WM_DELETE_WINDOW", self.shutdown)
        root.after(30, self.poll)
        root.after(200, self.tick)
        threading.Thread(target=self.boot_thread, daemon=True).start()


    def boot_thread(self):
        boot()
        welcome()
        self.q.put(("done", None))


    def apply_fonts(self):
        self.font = (self.family, self.size)
        self.bold = (self.family, self.size, "bold")
        self.text.configure(font=self.font)
        self.entry.configure(font=self.font)
        self.prompt_lbl.configure(font=self.bold)
        self.status.configure(font=(self.family, max(8, self.size - 2)))
        for name in self.tags:
            self.style_tag(name)

    def apply_theme(self, name, save=True):
        self.theme_name, t = name, THEMES[name]
        self.theme = t
        self.root.configure(bg=t["bg"])
        for w in (self.frame, self.row):
            w.configure(bg=t["bg"])
        self.text.configure(bg=t["bg"], fg=t["fg"], insertbackground=t["fg"],
                            selectbackground=t["barfg"], selectforeground=t["bg"])
        self.entry.configure(bg=t["bg"], fg=t["entry"], insertbackground=t["entry"])
        self.prompt_lbl.configure(bg=t["bg"], fg=t["pal"]["32"])
        self.status.configure(bg=t["bar"], fg=t["barfg"])
        self.sb.configure(bg=t["bar"], troughcolor=t["bg"])
        for tag in self.tags:
            self.style_tag(tag)
        if save:
            self.shell.vfs.fs["/etc/theme"] = name + "\n"
            self.shell.vfs.save()

    def zoom(self, d):
        self.size = max(7, min(32, self.size + d))
        self.apply_fonts()
        self.text.see("end")
        return "break"

    def tick(self):
        total, used = get_ram()
        ram = f"RAM {used}/{total} MiB" if total and used is not None else ""
        self.status.configure(text=f"{self.shell.user}@{self.shell.host}   {self.shell.cwd}   "
                                   f"{ram}   up {fmt_uptime(time.time() - BOOT_TIME)}   "
                                   f"{time.strftime('%H:%M')}")
        self.root.after(1000, self.tick)

    # ---- rendering ----
    def style_tag(self, name):
        code, b = name.split("_")
        col = self.theme["pal"].get(code, self.theme["fg"])
        self.text.tag_configure(name, foreground=col, font=self.bold if b == "1" else self.font)

    def tag_for(self):
        name = f"{self.fg or 'x'}_{int(self.is_bold)}"
        if name not in self.tags:
            self.tags.add(name)
            self.style_tag(name)
        return name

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
                    elif code in self.theme["pal"]:
                        self.fg = code
            elif kind == "J":
                self.text.delete("1.0", "end")
        if pos < len(s):
            self.text.insert("end", s[pos:], self.tag_for())
        self.text.configure(state="disabled")
        self.text.see("end")

    def update_prompt(self):
        self.prompt_lbl.configure(text=ANSI.sub("", self.shell.prompt()))


    def poll(self):
        try:
            while True:
                kind, data = self.q.get_nowait()
                if kind == "text":
                    self.render(data)
                elif kind == "done":
                    self.busy = False
                    if not self.shell.running:
                        self.shutdown()
                        return
                    self.update_prompt()
                elif kind == "edit":
                    self.open_editor(data)
                elif kind == "theme":
                    self.apply_theme(data)
        except queue.Empty:
            pass
        self.root.after(30, self.poll)

    def on_enter(self, event=None):
        if self.busy:
            return "break"
        line = self.entry.get().strip()
        self.entry.delete(0, "end")
        self.render(self.shell.prompt() + line + "\n")
        if not line:
            return "break"
        self.history.append(line)
        self.shell.history.append(line)
        self.hist_i = len(self.history)
        self.busy = True
        threading.Thread(target=self.worker, args=(line,), daemon=True).start()
        return "break"

    def worker(self, line):
        try:
            self.shell.execute(line)
        except Exception as e:
            print(f"error: {e}")
        self.q.put(("done", None))

    def on_up(self, event=None):
        if self.history and self.hist_i > 0:
            self.hist_i -= 1
            self.entry.delete(0, "end")
            self.entry.insert(0, self.history[self.hist_i])
        return "break"

    def on_down(self, event=None):
        self.entry.delete(0, "end")
        if self.hist_i < len(self.history) - 1:
            self.hist_i += 1
            self.entry.insert(0, self.history[self.hist_i])
        else:
            self.hist_i = len(self.history)
        return "break"

    def on_tab(self, event=None):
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

    def on_copy(self, event=None):
        try:
            if self.text.tag_ranges("sel"):
                self.root.clipboard_clear()
                self.root.clipboard_append(self.text.get("sel.first", "sel.last"))
                return "break"
        except tk.TclError:
            pass
        return None

    def on_text_click(self, event=None):
        if not self.text.tag_ranges("sel"):
            self.entry.focus_set()


    def open_editor(self, path):
        vfs, t = self.shell.vfs, self.theme
        win = tk.Toplevel(self.root)
        win.title(f"nano - {path}")
        win.geometry("700x460")
        win.configure(bg=t["bg"])
        bar = tk.Frame(win, bg=t["bar"])
        bar.pack(side="top", fill="x")
        info = tk.Label(bar, text="Ctrl+S = save", bg=t["bar"], fg=t["barfg"], anchor="w", padx=8)
        info.pack(side="left", pady=3)
        body = tk.Text(win, undo=True, wrap="none", font=self.font, bg=t["bg"], fg=t["fg"],
                       insertbackground=t["entry"], borderwidth=0, highlightthickness=0, padx=8, pady=8)
        body.pack(fill="both", expand=True)
        if vfs.is_file(path):
            body.insert("1.0", vfs.fs[path])
        body.focus_set()

        def save(event=None):
            vfs.fs[path] = body.get("1.0", "end-1c")
            vfs.save()
            info.configure(text=f"Saved at {time.strftime('%H:%M:%S')}  (Ctrl+S = save)")
            return "break"

        tk.Button(bar, text="Save", command=save, relief="flat", bg=t["bar"], fg=t["fg"]).pack(side="right", padx=6)
        win.bind("<Control-s>", save)
        body.bind("<Control-s>", save)


    def shutdown(self):
        global UI
        try:
            self.shell.vfs.save()
        finally:
            sys.stdout, sys.stderr = self.old_stdout, self.old_stderr
            UI = None
            self.root.destroy()


def main_gui():
    global USE_COLOR
    USE_COLOR = True
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    if "--cli" in sys.argv or tk is None:
        if tk is None:
            print("tkinter not found (Linux: sudo apt install python3-tk) - using terminal mode.\n")
        main_terminal()
    else:
        main_gui()