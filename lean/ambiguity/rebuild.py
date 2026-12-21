"""Verify the ambiguity supplement offline with a fresh project build and kernel replay."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import types
import zipfile

ROOT = Path(__file__).resolve().parent
REVERSAL = ROOT.parent / "reversal"
FILES = {
    "verify-ratio.py": "0710e1a2e8953830b26beee6a28d95302dec2ca46a76f14cb41a5e9fef7f93d6",
    "rebuild-windows.py": "50cb1b8e1fa960108fd93950dfc330f077b88c84e4c3aff2924ce141ff62e732",
    "ratio-pins.json": "a5405ddd9ea0558fc57ff2ce0de0b3fd715d0b22c327006a0269b75b7e798529",
    "ratio-inputs.sha256": "efc4dd7e5085c487cf77b40eabbe61f0c334286f69d44500fc5f43e7bcb95a56",
    "upstream.sha256": "48538e93162e122a2fc64f43c13fe23666b88f59cf0c11179dcee7ee5ce0d73f",
}
REVISION = "aa63b2417400c90ba5b627e133247c066fdc3dd1"
PACKAGE = "separating-words-polylog-lower-bound-" + REVISION + "/revision/lean/"
GIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
INPUT_HASH = "a7a4bd5beac20a863e6302a18b4e8e204aa2410fda959cd007edc5e7746bd0b3"
PROJECT_COUNT = 280
UPSTREAM_COUNT = 95
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|partial|native_decide|sorryAx|ofReduceBool|"
                       r"ofReduceNat|implemented_by|extern|run_cmd|run_tac|builtin_initialize|initialize|macro|elab)\b|#eval")


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(path, value):
    need(path.is_file() and digest(path) == value.lower(), "Digest mismatch for " + path.name)


def manifest(path, expected):
    require(path, expected)
    ans = {}
    for line in path.read_text("utf-8").splitlines():
        h, name = line.split("  ")
        need(re.fullmatch(r"[a-zA-Z0-9._/-]+", name) and not name.startswith("/") and ".." not in name
             and re.fullmatch(r"[a-f0-9]{64}", h) and name not in ans, "Check the input manifest")
        ans[name] = h
    return ans


def local():
    entries = manifest(ROOT / "inputs.sha256", INPUT_HASH)
    paths = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*.lean")}
    need(paths | {"lean-toolchain", "tools/roots.txt"} == set(entries), "Check the full source inventory")
    for name in sorted(entries):
        require(ROOT / name, entries[name])
    need((ROOT / "lean-toolchain").read_text("utf-8").strip() == "leanprover/lean4:v4.19.0", "Compiler pin")
    paths.remove("tools/Replay.lean")
    need(len(paths) == PROJECT_COUNT and "Reference/Natural/Square.lean" in paths, "Missing proof modules")
    need(all(re.fullmatch(r"(?:WSA|Reference)/[\w/]+\.lean", p) for p in paths), "Unexpected proof path")
    return {p[:-5].replace("/", "."): (ROOT / p).read_bytes() for p in sorted(paths)}


def imports(name, data):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode("utf-8-sig"), flags=re.S)
    bad = FORBIDDEN.search(code)
    if bad:
        raise RuntimeError(f"Disallowed source keyword in {name} ({bad.group()})")
    result = re.findall(r"^[ \t]*import[ \t]+([\w.\x27]+)[ \t]*\r?$", code, re.M)
    need(len(result) == len(re.findall(r"^\s*import\b", code, re.M)), "Check import syntax in " + name)
    return result


def sources(archive, pins):
    require(archive, pins["archive"]["dfa.zip"])
    upstream = manifest(REVERSAL / "upstream.sha256", FILES["upstream.sha256"])
    data = local()
    public, project, active = [], [], set()
    with zipfile.ZipFile(archive) as z:
        need(z.comment == REVISION.encode("ascii"), "Upstream revision")
        def visit(name):
            if name in public or name in project:
                return
            need(name not in active, "Circular dependency on " + name)
            active.add(name)
            external = name.startswith("DFA.")
            if external:
                rel = name.replace(".", "/") + ".lean"
                need(rel in upstream, "Unknown public source " + rel)
                value = z.read(PACKAGE + rel)
                need(hashlib.sha256(value).hexdigest() == upstream[rel], "Upstream digest for " + name)
                data[name] = value
            need(name in data, "Missing project source " + name)
            for dep in imports(name, data[name]):
                if dep.startswith(("DFA.", "Reference.", "WSA.")):
                    need(not external or dep.startswith("DFA."), "Unexpected dependency " + dep)
                    need(external or not dep.startswith("DFA.") or dep in public, "Additional public import " + dep)
                    visit(dep)
                else:
                    need(dep.split(".")[0] in {"Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop"},
                         "Unexpected library " + dep)
            active.remove(name)
            (public if external else project).append(name)
        for name in ["DFA.Transfer", "DFA.NaturalInverse", "DFA.SmallSupport"]:
            visit(name)
        need(len(public) == UPSTREAM_COUNT, "Upstream dependency count")
        for name in sorted(k for k in data if not k.startswith("DFA.")):
            visit(name)
    need(len(project) == PROJECT_COUNT and len(project) + len(public) == len(data), "Source count")
    return data, public, project


def execute(run, exe, math, data, public, project):
    exe, math = exe.resolve(strict=True), math.resolve(strict=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env["LEAN_NUM_THREADS"] = env["RAYON_NUM_THREADS"] = "1"
    if sys.platform == "win32":
        require(exe, "f59b0c515f65dbf96526279d77fb43152f76bdd77f5fb94f387b75139fafe68c")
    need(subprocess.check_output([exe, "--githash"], env=env).decode().strip() == GIT, "Wrong Lean commit")
    version = subprocess.check_output([exe, "--version"], env=env, text=True).strip()
    need("version 4.19.0," in version, "Wrong Lean version")
    print(version, flush=True)
    require(math / "lake-manifest.json", "5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752")
    require(math / "Mathlib/Computability/NFA.lean",
            "a8caf508922bbb2d39c7d486fe354687f78c1e3d35cf92b837cbab1c0bff00a2")
    packages = json.loads((math / "lake-manifest.json").read_bytes())["packages"]
    libs = [math] + [math / ".lake/packages" / p["name"] for p in packages]
    dest, ext = run / "proof", run / "sources"
    dest.mkdir()
    ext.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [dest] + [p / ".lake/build/lib/lean" for p in libs]))
    def lean(folder, flags):
        subprocess.run([exe, "-j1", "--trust=0", *flags], cwd=folder, env=env,
                       stdin=subprocess.DEVNULL, check=True)
    start = time.monotonic()
    for name in public + project:
        foreign = name.startswith("DFA.")
        src = ext if foreign else ROOT
        path = Path(name.replace(".", "/") + ".lean")
        raw = data[name]
        if foreign:
            (src / path).parent.mkdir(exist_ok=True, parents=True)
            with (src / path).open("xb") as f:
                f.write(raw)
        out = dest / path.with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        need(not out.exists(), "Duplicate object " + name)
        sha = hashlib.sha256(raw).hexdigest()
        require(src / path, sha)
        print(name, sha, "imports", " ".join(imports(name, raw)), flush=True)
        flags = ["-DautoImplicit=false", "-DwarningAsError=true"] if foreign else []
        lean(src, [*flags, "-o", out, path])
        require(src / path, sha)
        need(out.is_file(), "Missing object " + name)
    need(len(list(dest.rglob("*.olean"))) == len(data), "Object count")
    local()
    lean(ROOT, ["--run", "tools/Replay.lean", *project, *public])
    local()
    print(f"Clean build and replay passed for {len(project)} modules in {time.monotonic()-start:.1f} seconds.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="directory with the reversal archive inventory for Windows")
    parser.add_argument("--scratch", type=Path, help="parent of a new temporary directory outside the sources")
    parser.add_argument("--lean", type=Path, help="path to the Lean 4.19.0 executable")
    parser.add_argument("--mathlib", type=Path, help="pinned Mathlib directory with build products")
    parser.add_argument("--xu-archive", type=Path, help="pinned Xu–Regan archive")
    parser.add_argument("--check-only", action="store_true", help="check the source inventory without compiling")
    args = parser.parse_args()
    if args.archives:
        if args.xu_archive or args.lean or args.mathlib:
            parser.error("Choose either --archives or the individual input paths")
        if sys.platform != "win32" and not args.check_only:
            parser.error("The prebuilt archives target Windows. Use the individual input paths on this platform.")
    elif not args.xu_archive or (not args.check_only and not (args.lean and args.mathlib)):
        parser.error("Use --archives or provide --lean, --mathlib and --xu-archive")
    for name, value in FILES.items():
        require(REVERSAL / name, value)
    pins = json.loads((REVERSAL / "ratio-pins.json").read_bytes())
    if args.archives:
        base = args.archives.resolve(strict=True)
        helper = runpy.run_path(str(REVERSAL / "rebuild-windows.py"))
        helper["BUILD"]["sources"]()
        cache = helper["check_cache"](base, pins)
        archive = base / "dfa.zip"
    else:
        archive = args.xu_archive.resolve(strict=True)
    data, public, project = sources(archive, pins)
    print("Xu–Regan", REVISION, "archive", digest(archive), flush=True)
    print(f"Checked inputs for {len(public)} public modules.", flush=True)
    print("Checked project modules", len(project), "input list", INPUT_HASH, flush=True)
    if args.check_only:
        print("Input check only. No project build or replay.")
        return
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    need(scratch.is_dir() and not scratch.is_relative_to(ROOT.parent), "Choose scratch outside the proof sources")
    if args.archives:
        need(shutil.disk_usage(scratch).free >= (6 << 30), "Allow at least 6 GiB free for scratch")
    with tempfile.TemporaryDirectory(prefix="wsa-", dir=scratch) as fresh:
        run = Path(fresh).resolve(strict=True)
        need(run.parent == scratch and not ROOT.is_relative_to(run), "Invalid scratch path")
        if args.archives:
            helper["recreate"](run, types.SimpleNamespace(prepare_only=True), base, cache, pins)
            exe, math = run / "compiler/bin/lean.exe", run / "mathlib"
        else:
            exe, math = args.lean, args.mathlib
        execute(run, exe, math, data, public, project)


if __name__ == "__main__":
    main()
