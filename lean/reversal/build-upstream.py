"""Compile only the public DFA modules needed by this verification, in import order."""
import argparse
import hashlib
import pathlib
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument("source", type=pathlib.Path)
parser.add_argument("out", type=pathlib.Path)
parser.add_argument("--resume", action="store_true")
parser.add_argument("--upto", default="LogPaper", choices=["Transfer","LogGain","LogPaper"])
cfg = parser.parse_args()
src, out = cfg.source.resolve(), cfg.out.resolve()
digests = pathlib.Path(__file__).with_name("upstream.sha256")
order = []
def visit(name):
    if name in order:
        return
    body = (src / "DFA" / (name + ".lean")).read_text(encoding="utf-8")
    for line in body.splitlines():
        if line.startswith("import DFA."):
            match = re.fullmatch(r"import DFA\.(\w+)\s*(?:--.*)?", line)
            if not match:
                raise RuntimeError(line)
            visit(match.group(1))
    order.append(name)

visit("Transfer")
visit(cfg.upto)
expected = {path: h for h,path in [x.split("  ") for x in digests.read_text().splitlines()]}
for name in order:
    path = "DFA/" + name + ".lean"
    if hashlib.sha256((src/path).read_bytes()).hexdigest() != expected[path]:
        raise RuntimeError("Digest mismatch " + path)
print("Pinned dependency hashes verified", len(order), flush=True)
if not cfg.resume and (out/"DFA").exists():
    raise RuntimeError("Start a clean build with an empty target")
(out/"DFA").mkdir(parents=True, exist_ok=True)
for i,name in enumerate(order):
    obj = out / "DFA" / (name + ".olean")
    if cfg.resume and obj.is_file():
        continue
    start = time.monotonic()
    p = subprocess.run(["lean","-j1","--trust=0","-DautoImplicit=false",
                        "-DwarningAsError=true","-o",str(obj),"DFA/"+name+".lean"],
                       cwd=src,stdin=subprocess.DEVNULL)
    if p.returncode:
        sys.exit(p.returncode)
    print(f"{i+1}/{len(order)} DFA.{name} {time.monotonic()-start:.2f}",flush=True)
