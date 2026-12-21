"""Verify the Two small NFAs and the cost of deterministic separation release and reproduce its finite checks. Requires Python 3.11+."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPER = "Two-small-NFAs-and-the-cost-of-deterministic-separation"
PROGRAMS = ('endpoints', 'affine', 'delays', 'column', 'two_returns', 'twins')
SUPPORT = ()
LOCAL = {"README.md", "typeset.py", "verify.py", *SUPPORT}
LOCAL.update(f"{p}.{ext}" for p in PROGRAMS for ext in ("py", "txt"))
FILES = {PAPER + ".pdf", PAPER + ".md", "LICENSE"} | {"checks/paired/" + f for f in LOCAL}


def check_files():
    seen = set()
    for line in (HERE/"SHA256SUMS").read_text("ascii").splitlines():
        h, name = line.split("  ", 1)
        if name not in FILES or name in seen or not re.fullmatch(r"[a-f0-9]{64}", h):
            raise ValueError("Check inventory")
        f = ROOT/name
        if f.is_symlink() or f.parent.is_symlink() or f.resolve() != f or sha256(f.read_bytes()).hexdigest() != h:
            raise ValueError("File mismatch for "+name)
        seen.add(name)
    if seen != FILES:
        raise ValueError("Incomplete inventory")


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise RuntimeError("Enable assertions and use Python 3.11 or later")
    check_files()
    print(len(FILES), "file hashes match", flush=True)
    boot = ("import sys,runpy;from pathlib import Path;"
            "sys.path.insert(0,str(Path.cwd()));sys.argv=sys.argv[1:];"
            "runpy.run_path(sys.argv[0],run_name='__main__')")
    for p in PROGRAMS:
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-u", "-c", boot, p+".py"]
        if p == "twins":
            cmd.append("--full")
        result = subprocess.run(cmd, check=True, cwd=HERE, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.stderr or result.stdout.replace(b"\r\n", b"\n") != (HERE/(p+".txt")).read_bytes():
            raise ValueError("Check output from "+p)
        print(p, "matched", len(result.stdout.splitlines()), "lines", flush=True)
    check_files()
    print("All recorded outputs reproduced. These checks cover finite instances.")


if __name__ == "__main__":
    main()
