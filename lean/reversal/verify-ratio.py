"""Offline reversal verification under Lean 4.19.0. Requires built Mathlib, including NFA."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile


HERE = Path(__file__).resolve().parent
SOURCES = """
Finite/Ratio Returns/Marked Returns/Contract Returns/Entry
Returns/Code Returns/Uniform Returns/Check Arithmetic/Common
Ratio/Elementary Arithmetic/Log Ratio/Transfer Ratio/Consequences
Ratio/Maximum Ratio/Check Models/Library Models/Costs
Returns/General Ratio/Rounds Ratio/Schedule Ratio/ConstructionCheck
Models/Either Ratio/Floor Ratio/Direct Ratio/DirectCheck Ratio/Identity Ratio/Inversion Ratio/Witnesses Ratio/Estimate
Ratio/EstimateCheck Models/Example Ratio/Result Ratio/Audit
""".split()
EXTRA = ["lean-toolchain", "upstream.sha256", "ratio-pins.json",
         "ReplayRatio.lean", "verify-ratio.py", "build-upstream.py"]
PINNED = {x + ".lean" for x in SOURCES} | set(EXTRA)
ROOTS = {"elementary": ("Transfer", 24), "estimate": ("LogGain", 29),
         "full": ("LogPaper", len(SOURCES))}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def manifest(path: Path) -> dict[str, str]:
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        if not m or m[2] in result or m[2].startswith("/") or ".." in m[2]:
            raise RuntimeError(f"Bad digest record in {path.name}")
        result[m[2]] = m[1]
    return result


def require(path: Path, expected: str) -> None:
    if digest(path) != expected.lower():
        raise RuntimeError(f"Digest mismatch {path}")


def sources() -> str:
    pins = manifest(HERE / "ratio-inputs.sha256")
    if set(pins) != PINNED:
        raise RuntimeError(f"Expected certificate inventory differs: {sorted(set(pins) ^ PINNED)}")
    for name, h in pins.items():
        p = HERE / name
        require(p, h)
        if p.suffix == ".lean" and p.name != "ReplayRatio.lean":
            body = p.read_text(encoding="utf-8")
            if re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|partial|implemented_by|extern)\b", body):
                raise RuntimeError(f"Disallowed token in {name}")
    return digest(HERE / "ratio-inputs.sha256")


def public_files(path: Path, target: str) -> dict[str, str]:
    hashes = manifest(HERE / "upstream.sha256")
    data: dict[str, str] = {}

    def add(module: str) -> None:
        name = "DFA/" + module + ".lean"
        if name in data:
            return
        src = path / name
        require(src, hashes[name])
        data[name] = hashes[name]
        for line in src.read_text(encoding="utf-8").splitlines():
            if line.startswith("import DFA."):
                m = re.fullmatch(r"import DFA\.(\w+)\s*(?:--.*)?", line)
                if not m:
                    raise RuntimeError(f"Unrecognized import {line}")
                add(m[1])

    add("Transfer")
    add(target)
    return data


def aggregate(folder: Path, paths: list[str]) -> str:
    h = hashlib.sha256()
    for name in sorted(paths):
        s = f"{digest(folder / name)}  {name}\n"
        h.update(s.encode("utf-8"))
    return h.hexdigest()


def check_archives(folder: Path, pins: dict) -> None:
    revisions = {m["name"] + ".zip": m["rev"] for m in pins["packages"]}
    revisions["dfa.zip"] = pins["public"]["rev"]
    for name, sha in pins["archive"].items():
        require(folder / name, sha)
        if name in revisions:
            with zipfile.ZipFile(folder / name) as z:
                if z.comment.decode("ascii") != revisions[name]:
                    raise RuntimeError("Unexpected revision " + name)
    print("Verified original archive digests and revision tags", len(pins["archive"]), flush=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public", type=Path, required=True, help="Pinned revision/lean")
    parser.add_argument("--mathlib", type=Path, required=True, help="Pinned Mathlib project")
    parser.add_argument("--packages", type=Path, help="Default is MATHLIB/.lake/packages")
    parser.add_argument("--archives", type=Path, help="Optional original Windows cache ZIPs")
    parser.add_argument("--reuse-upstream", type=Path, help="Prebuilt public DFA objects only")
    parser.add_argument("--expect-objects", help="Require a given public object inventory digest")
    parser.add_argument("--stage", choices=list(ROOTS), default="full")
    parser.add_argument("--scratch", type=Path, help="Existing writable directory for build outputs")
    args = parser.parse_args()
    base = args.public.resolve(strict=True)
    math = args.mathlib.resolve(strict=True)
    deps = (args.packages or math / ".lake/packages").resolve(strict=True)
    scratch = (args.scratch or Path(tempfile.gettempdir())).resolve(strict=True)
    source_hash = sources()
    pins = json.loads((HERE / "ratio-pins.json").read_text(encoding="utf-8"))
    pub = pins["public"]
    require(base / "lake-manifest.json", pub["manifest"])
    require(math / "lake-manifest.json", pins["mathlibManifest"])
    require(math / "Mathlib/Computability/NFA.lean", pins["mathlibNFA"])
    packages = json.loads((base / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if [{k: p[k] for k in ("name", "url", "rev")} for p in packages] != pins["packages"]:
        raise RuntimeError("Package resolution changed")
    for source in [HERE, base, math]:
        if (source / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.19.0":
            raise RuntimeError(f"Unexpected toolchain in {source}")
    if args.archives:
        check_archives(args.archives.resolve(strict=True), pins)
    target, count = ROOTS[args.stage]
    public = public_files(base, target)
    if args.stage == "full" and len(public) != 373:
        raise RuntimeError("Wrong size of the public closure")
    paths = [math / ".lake/build/lib/lean"] + [
        deps / p["name"] / ".lake/build/lib/lean" for p in packages if p["name"] != "mathlib"]
    for path in paths:
        for name in ["DFA", "Finite", "Ratio", "Returns", "Models", "Arithmetic"]:
            if (path / name).exists() or (path / (name + ".olean")).exists():
                raise RuntimeError(f"Shadow module under {path}: {name}")
    if not (paths[0] / "Mathlib/Computability/NFA.olean").is_file():
        raise RuntimeError("Build Mathlib.Computability.NFA with the other Mathlib dependencies first.")
    print("Reversal stage", args.stage, flush=True)
    print("Checked local verification files", len(PINNED), source_hash, flush=True)
    print("Public revision", pub["rev"], "modules", len(public), flush=True)
    print("Mathlib revision", packages[0]["rev"], "additional packages", len(packages) - 1, flush=True)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]:
        env.pop(var, None)
    lean = ["lean", "-j1", "--trust=0", "-DwarningAsError=true"]

    def invoke(cmd: list[str], cwd: Path = HERE) -> str:
        parts = []
        with subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8") as child:
            for line in child.stdout:
                parts.append(line)
                print(line, end="", flush=True)
            rc = child.wait()
            if rc:
                raise subprocess.CalledProcessError(rc, cmd)
        body = "".join(parts)
        if re.search(r"PANIC|error:|uncaught exception|declaration uses 'sorry'", body):
            raise RuntimeError("Failure diagnostic")
        return body

    ver = invoke(["lean", "--version"])
    if "version 4.19.0," not in ver or pins["commit"] not in ver:
        raise RuntimeError("Lean toolchain mismatch")
    with tempfile.TemporaryDirectory(prefix="reversal-", dir=scratch) as fresh:
        tmp = Path(fresh).resolve(strict=True)
        if tmp.parent != scratch or not tmp.name.startswith("reversal-"):
            raise RuntimeError("Unexpected scratch directory")
        local = tmp / "local"
        local.mkdir()
        objects = args.reuse_upstream.resolve(strict=True) if args.reuse_upstream else tmp / "public"
        for name in ["Finite", "Ratio", "Returns", "Models", "Arithmetic"]:
            if (objects / name).exists() or (objects / (name + ".olean")).exists():
                raise RuntimeError("Unexpected local module on public search path")
        env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *paths]))
        if not args.reuse_upstream:
            print("Building the public dependency from pinned sources", flush=True)
            subprocess.run([sys.executable, "-I", "-B", "-u", "-X", "utf8", "build-upstream.py",
                            str(base), str(objects), "--upto", target],
                           cwd=HERE, env=env, check=True, stdin=subprocess.DEVNULL)
        else:
            print("Reusing public objects. All local objects will be rebuilt.", flush=True)
        objnames = [name.removesuffix(".lean") + ".olean" for name in public]
        fingerprint = aggregate(objects, objnames)
        if args.expect_objects and args.expect_objects.lower() != fingerprint:
            raise RuntimeError("Public object digest mismatch")
        print("Public object inventory SHA-256", fingerprint, flush=True)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [local, objects, *paths]))
        audited = set()
        for module in SOURCES[:count]:
            out = local / (module + ".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            print("Building", module, flush=True)
            response = invoke([*lean, "-o", str(out), module + ".lean"])
            if not out.is_file():
                raise RuntimeError(f"Missing generated object {module}")
            src = (HERE / (module + ".lean")).read_text(encoding="utf-8")
            expected = set(re.findall(r"^#print axioms ([\w.]+)$", src, re.M))
            got = set()
            for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", response):
                if set(axioms.split(", ")) - AXIOMS or decl in audited or decl in got:
                    raise RuntimeError(f"Unexpected axiom profile or duplicate for {decl}")
                got.add(decl)
            for decl in re.findall(r"'([^']+)' does not depend on any axioms", response):
                if decl in audited or decl in got:
                    raise RuntimeError(f"Duplicate axiom profile for {decl}")
                got.add(decl)
            if got != expected:
                raise RuntimeError(f"Audit mismatch in {module}: {sorted(got ^ expected)}")
            audited |= got
        print("Fresh local modules", count, "named axiom checks", len(audited), flush=True)
        replay = invoke([*lean, "--run", "ReplayRatio.lean", args.stage])
        if "Kernel accepted " not in replay or "Verified " not in replay:
            raise RuntimeError("Missing replay result")
        for label, size in (("Local", count), ("Public", len(public))):
            if not re.search(fr"{label} proof includes \d+ theorem declarations in {size} modules\.", replay):
                raise RuntimeError(f"Unexpected {label} import count in replay")
        if sources() != source_hash or public_files(base, target) != public:
            raise RuntimeError("Sources changed during verification")
        if aggregate(objects, objnames) != fingerprint:
            raise RuntimeError("Public objects changed during verification")
    print("Rehashed all inputs and public objects. Verification passed.", flush=True)


if __name__ == "__main__":
    main()
