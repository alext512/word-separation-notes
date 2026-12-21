# Reproducing the Lean checks

**For [the ambiguity paper](ambiguity/README.md)** use the separate reader in that directory. Its Windows build reuses the reversal archive inventory. Its proof run starts from fresh project and Xu–Regan sources.

## Reversal and last-gap

Run the commands below from the directory containing this file. The examples use PowerShell and Python 3.11 or newer, with no third-party Python packages. A failed command returns a nonzero exit code. Keep the projects in **separate search paths**. They share some module names.

For a quick check without Lean, run the two example programs. These test small inputs only.

```powershell
python -I -B -X utf8 -u reversal/check-small.py
python -I -B -X utf8 -u last-gap/check-gap.py
```

## Route A · Windows x86-64 archives

Choose an archive directory and an existing writable temporary directory. Keep paths short and allow at least 6 GiB free for scratch space in addition to the archives. The optional [archive helper](archives.py) can print the entire file list with expected hashes and URLs. **Only the explicit `--download` command contacts the network.** It fetches missing files, checks SHA-256 digests and stops on a mismatch. Existing files are checked and reused. The two inventories overlap. A reader interested in one paper can skip the other project's commands.

```powershell
$base = Join-Path $HOME 'lean-archives'
$temp = [System.IO.Path]::GetTempPath()
python -I -B -X utf8 archives.py last-gap --list
python -I -B -X utf8 archives.py last-gap --download $base
python -I -B -X utf8 archives.py reversal --download $base
```

Run either verifier offline. It verifies the archive and cache hashes before extraction, unpacks Lean and the sources, restores Mathlib's cache with leantar, builds `Mathlib.Computability.NFA` from source and builds the proof modules in a fresh temporary directory. Reversal also rebuilds the required modules from the public DFA project.

```powershell
python -I -B -X utf8 -u last-gap/rebuild-gap-windows.py --archives $base --scratch $temp
if ($LASTEXITCODE -ne 0) { throw 'Last-gap check failed' }
python -I -B -X utf8 -u reversal/rebuild-windows.py --archives $base --scratch $temp --stage full
if ($LASTEXITCODE -ne 0) { throw 'Reversal check failed' }
```

Use `--hash-only` on either rebuild command for a quick inventory check, or `--prepare-only` to check extraction and the NFA build. Neither mode checks the theorems. The inventories comprise 11 ZIPs and 1,790 Mathlib cache files for [last-gap](last-gap/gap-cache.sha256) and 12 ZIPs and 2,661 cache files for [reversal](reversal/ratio-cache.sha256). They pin [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0), [leantar 0.1.15](https://github.com/digama0/leangz/releases/tag/v0.1.15), Mathlib and eight packages. The [last-gap pins](last-gap/gap-pins.json) and [reversal pins](reversal/ratio-pins.json) identify the exact inputs.

Remote files can disappear or be re-archived with different bytes. If that happens, use the native route with the pinned sources. Keep the recorded hashes intact.

## Route B · Existing Lean and built Mathlib

Use Lean 4.19.0 (commit starting `6caaee842e94`) on the executable search path. Set `$math` to [Mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), including its manifest, sources and compiled objects. The pinned dependent packages normally reside in `.lake/packages` under Mathlib. Use `--packages` for an alternative package parent. Each library's compiled modules belong under its own `.lake/build/lib/lean`. Use the same revisions and LF line endings.

For reversal, set `$dfa` to [revision/lean at aa63b241](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean), including its matching `lake-manifest.json` and `DFA/` sources. Build the Mathlib imports first, including `Mathlib.Computability.NFA`. The verifiers do not invoke Lake or resolve packages.

```powershell
python -I -B -X utf8 -u last-gap/verify-gap.py --mathlib $math
if ($LASTEXITCODE -ne 0) { throw 'Last-gap check failed' }
python -I -B -X utf8 -u reversal/verify-ratio.py --mathlib $math --public $dfa --stage full
if ($LASTEXITCODE -ne 0) { throw 'Reversal check failed' }
```

The reversal command builds the public DFA dependency unless given `--reuse-upstream <directory>`. A reused object directory contains `DFA/`. Add `--expect-objects <sha256>` to check its inventory against a known build. The Windows full-stage object inventory used for this release had digest `30cea9231f7a95e98482679327dd33ef10590bc85d6150a40b0ea6d381e0adb0`. Compiled objects may differ across installations. Whichever route you use, the local proofs are built afresh.

| Reversal stage | Upstream modules | Local modules | Scope added |
| --- | ---: | ---: | --- |
| `elementary` | 6 | 24 | Transfer, elementary rate, direct implication from an assumed identity estimate |
| `estimate` | 180 | 29 | Identity correspondence, inversion and simultaneous witnesses |
| `full` | 373 | 32 | Strongest result from the **explicit classification hypothesis** |

## Reading the result

Check for successful process exit and the final `Verification passed.` line in each verifier's output. The scripts check [38 reversal inputs](reversal/ratio-inputs.sha256) or [54 last-gap inputs](last-gap/gap-inputs.sha256), compile with one Lean worker, `--trust=0` and warnings as errors, and compare the named axiom profiles. They check the inputs again after replay. The replay programs [ReplayRatio.lean](reversal/ReplayRatio.lean) and [ReplayGap.lean](last-gap/ReplayGap.lean) run separately from the proofs.

Each replay checks dependencies of selected statements, then collects logical declarations across the proof modules, including their transitive imports as needed. It checks the three allowed axioms against Lean's Init, replays declarations into an empty kernel environment and compares types and universe parameters. The quotient primitive adds three companion declarations, explaining the difference between the entry and type counts. See the [release results](README.md) and the [reversal premise](reversal/README.md).
