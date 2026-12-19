"""List, check or retrieve public Windows inputs. Only --download uses the network."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tempfile
from urllib.request import urlopen


HERE = Path(__file__).resolve().parent
PROJECTS = {"reversal": "ratio", "last-gap": "gap"}


def inventory(project):
    root, stem = HERE / project, PROJECTS[project]
    pins = json.loads((root / (stem + "-pins.json")).read_text(encoding="utf-8"))
    origins = {
        "lean.zip": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-windows.zip",
        "leantar.zip": "https://github.com/digama0/leangz/releases/download/v0.1.15/leantar-v0.1.15-x86_64-pc-windows-msvc.zip",
        "mathlib.zip": "https://codeload.github.com/leanprover-community/mathlib4/zip/refs/tags/v4.19.0",
    }
    packages = [p for p in pins["packages"] if p["name"] != "mathlib"]
    if "public" in pins:
        packages.append({**pins["public"], "name": "dfa"})
    for p in packages:
        repo = p["url"].removeprefix("https://github.com/").removesuffix(".git")
        if not (re.fullmatch(r"[\w.-]+/[\w.-]+", repo) and re.fullmatch(r"[a-f0-9]{40}", p["rev"])
                and re.fullmatch(r"[\w-]+", p["name"])):
            raise ValueError("Invalid source pin")
        origins[p["name"] + ".zip"] = f"https://codeload.github.com/{repo}/zip/{p['rev']}"
    if origins.keys() != pins["archive"].keys():
        raise ValueError("Archive inventory mismatch")
    for name, url in origins.items():
        yield name, url, pins["archive"][name].lower()
    for line in (root / (stem + "-cache.sha256")).read_text(encoding="utf-8").splitlines():
        digest, name = line.split()
        if not re.fullmatch(r"[0-9a-f]{16}\.ltar", name):
            raise ValueError("Invalid cache file name")
        yield "lt/" + name, "https://lakecache.blob.core.windows.net/mathlib4/f/" + name, digest


def check(path, expected):
    with path.open("rb") as src:
        actual = hashlib.file_digest(src, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {path.name}. Expected {expected}, got {actual}")


def retrieve(path, url, digest):
    if path.exists():
        check(path, digest)
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        part = Path(tmp) / path.name
        with urlopen(url, timeout=120) as response, part.open("xb") as out:
            shutil.copyfileobj(response, out)
        check(part, digest)
        # Exclusive creation preserves any concurrent download.
        with path.open("xb") as out, part.open("rb") as src:
            shutil.copyfileobj(src, out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=PROJECTS)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="Print SHA-256, file and URL")
    mode.add_argument("--check", type=Path, metavar="DIR", help="Verify existing archives")
    mode.add_argument("--download", type=Path, metavar="DIR", help="Fetch missing files and verify hashes")
    args = parser.parse_args()
    files = list(inventory(args.project))
    for i, (name, url, digest) in enumerate(files, 1):
        if args.list:
            print(digest, name, url)
        elif args.check:
            check(args.check / name, digest)
        else:
            if i <= 12 or i % 100 == 0:
                print(i, "of", len(files), name, flush=True)
            retrieve(args.download / name, url, digest)
    if not args.list:
        print("Verified", len(files), "files.")


if __name__ == "__main__":
    main()
