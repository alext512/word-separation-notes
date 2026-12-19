"""Recreate reversal dependencies from the original Windows archives, entirely offline.

No downloads and no in-place installation. The public Lean proof, Mathlib and
its eight packages, Lean itself and all compiler outputs live in a fresh temp
directory until the run exits. Set --scratch to an existing local directory.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
BUILD = runpy.run_path(str(HERE / "verify-ratio.py"))
CACHE_HASH = "1de1ba68529c31df4e9142a9d8a927cc9e827a4140cd17e3e2fc2c2806e6edbc"
LEANTAR_HASH = "a623f68963b36b1c33ebe1c4fa0f73f4103f3282b940320a9c1d1b543744c3d2"


def extract(source: Path, target: Path, subdir: str = "") -> None:
    target.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(source) as archive:
        root = archive.infolist()[0].filename.split("/", 1)[0]
        prefix = root + "/" + (subdir.rstrip("/") + "/" if subdir else "")
        files = 0
        for item in archive.infolist():
            if item.is_dir() or not item.filename.startswith(prefix):
                continue
            name = item.filename.removeprefix(prefix)
            if source.name == "batteries.zip" and name == "docs/README.md":
                # This documentation link is not part of the proof.
                continue
            rel = PurePosixPath(name)
            if (not name or rel.is_absolute() or ".." in rel.parts or "\\" in name
                    or ":" in name or stat.S_ISLNK(item.external_attr >> 16)):
                raise RuntimeError(f"Invalid entry in {source.name}: {name}")
            leaf = target.joinpath(*rel.parts)
            if not leaf.resolve().is_relative_to(target):
                raise RuntimeError("Unexpected extraction path")
            leaf.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(item) as src, leaf.open("xb") as dst:
                shutil.copyfileobj(src, dst, 1 << 20)
            files += 1
        if not files:
            raise RuntimeError(f"Missing files in {source.name}")
        print("Extracted", source.name, files, flush=True)


def check_cache(base: Path, pins: dict) -> list[str]:
    BUILD["check_archives"](base, pins)
    cache = HERE / "ratio-cache.sha256"
    BUILD["require"](cache, CACHE_HASH)
    table = BUILD["manifest"](cache)
    if len(table) != 2661:
        raise RuntimeError("Unexpected cache inventory size")
    paths = []
    for name, digest in sorted(table.items()):
        if not re.fullmatch(r"[a-f0-9]{16}\.ltar", name):
            raise RuntimeError("Invalid cache file name")
        src = base / "lt" / name
        BUILD["require"](src, digest)
        paths.append(str(src))
    print("Verified original Mathlib cache files", len(paths), CACHE_HASH, flush=True)
    return paths


def recreate(run: Path, args, base: Path, files: list[str], pins: dict) -> None:
    lean = run / "compiler"
    archive = run / "archive"
    math = run / "mathlib"
    public = run / "public"
    deps = math / ".lake/packages"
    lib = ".lake/build/lib/lean"
    extract(base / "lean.zip", lean)
    extract(base / "leantar.zip", archive)
    extract(base / "dfa.zip", public, pins["public"]["subdir"])
    extract(base / "mathlib.zip", math)
    pp = [r["name"] for r in pins["packages"] if r["name"] != "mathlib"]
    for name in pp:
        extract(base / (name + ".zip"), deps / name)
    exe = archive / "leantar.exe"
    BUILD["require"](exe, LEANTAR_HASH)
    env = os.environ.copy()
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]:
        env.pop(var, None)
    env.update(LEAN_NUM_THREADS="1", RAYON_NUM_THREADS="1",
               PATH=str(lean / "bin") + os.pathsep + env["PATH"])
    subprocess.run([str(exe), "-x", "-j", "-"], cwd=math, env=env, check=True,
                   input=json.dumps(files).encode("utf-8"))
    env["LEAN_PATH"] = os.pathsep.join(map(str, [math / lib] + [deps / p / lib for p in pp]))
    src = "Mathlib/Computability/NFA"
    BUILD["require"](math / (src + ".lean"), pins["mathlibNFA"])
    dest = math / lib / (src + ".olean")
    if dest.exists():
        raise RuntimeError("NFA expected to be built separately")
    subprocess.run([str(lean / "bin/lean.exe"), "-j1", "--trust=0", "-o",
                    str(dest), src + ".lean"], cwd=math, env=env, check=True)
    print("Compiled Mathlib.Computability.NFA", BUILD["digest"](dest), flush=True)
    if args.prepare_only:
        print("Verified the temporary dependency layout only.", flush=True)
        return
    subprocess.run([sys.executable, "-I", "-B", "-u", "-X", "utf8", "verify-ratio.py",
                    "--public", str(public), "--mathlib", str(math), "--stage", args.stage,
                    "--scratch", str(run)], cwd=HERE, env=env, check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, required=True)
    parser.add_argument("--scratch", type=Path)
    parser.add_argument("--stage", choices=list(BUILD["ROOTS"]), default="full")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--hash-only", action="store_true")
    mode.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    base = args.archives.resolve(strict=True)
    print("Checked verification inventory", BUILD["sources"](), flush=True)
    pins = json.loads((HERE / "ratio-pins.json").read_text(encoding="utf-8"))
    files = check_cache(base, pins)
    if args.hash_only:
        return
    if sys.platform != "win32":
        parser.error("Use verify-ratio.py with a native Lean 4.19.0 instead.")
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    if shutil.disk_usage(scratch).free < (6 << 30):
        raise RuntimeError("Choose local scratch space with at least 6 GiB free")
    with tempfile.TemporaryDirectory(prefix="rev-", dir=scratch) as fresh:
        run = Path(fresh).resolve(strict=True)
        if run.parent != scratch or not run.name.startswith("rev-"):
            raise RuntimeError("Unexpected temporary path")
        recreate(run, args, base, files, pins)
    print("Temporary environment released.", flush=True)


if __name__ == "__main__":
    main()
