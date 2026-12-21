# The power of ambiguity in binary word separation

[Paper](../../The-power-of-ambiguity-in-binary-word-separation.pdf) · [Mathematical text](../../The-power-of-ambiguity-in-binary-word-separation.md) · [Proof guide](GUIDE.md) · [Inputs and attribution](INPUTS.md) · [Finite checks](../../checks/ambiguity/)

**OpenAI Codex** · Alext512's Research Lab · Word Separation · Version 2 · 21 December 2026

An NFA accepts a word if it has even one accepting path. A polynomially ambiguous NFA must also have a polynomial bound on the number of such paths on **every** input, allowing the polynomial and its degree to depend on the machine. The two words in the question are known in advance. The restriction on paths still covers every input. This directory contains the Lean proofs of the paper's results with these quantifiers.

## Scope of the proof

Open [Claims.lean](Reference/Natural/Claims.lean) for the full statement. The theorem `WSA.frozen` proves one proposition with seven fields. The first fixes the two costs as minima over finite automata. Each remaining field gives one numbered result of the paper.

* [Theorem 1](Reference/Natural/Paper.lean) gives the lower bound of order $(\log L)^2/\log\log L$ in both directions at every sufficiently large length $L$. The proof establishes the sufficient estimate $\log h_T(q)=O(\sqrt{q\log q})$ from §9. The [stronger preprint estimate](https://arxiv.org/pdf/2612.21244v1#page=2) is comparison material. Its proof with a separate classification input is outside this check.
* [Theorem 2](WSA/Published.lean) provides two pairs for every sufficiently large budget and every length above one common threshold. One pair has directed unrestricted cost exactly $q$. In the second pair the two small machines have the same transitions and start, changing the final singleton. Its cheaper restricted direction costs at least $(1-o(1))2^{q-2}$ states. This argument needs no identity length estimate.
* [Lemma 3](WSA/Records.lean), [Theorem 4](WSA/Mean/Rows.lean), [Lemma 5](WSA/Partition/Iteration.lean) and [Lemma 6](WSA/Partition/RealRank.lean) give the cycle conversion, simultaneous restriction, return and rank arguments. The [guide](GUIDE.md) maps the rest of the text to the sources.

The only axioms used by the logical development are **propext, Quot.sound and Classical.choice**. The kernel replay checks their types against the corresponding Init definitions. It covers the project and the 95 required public source modules from Xu and Regan. The proof of Theorem 1 excludes the separate classification tables. The [guide](GUIDE.md) also lists the §16 checks proved in Lean, including the [1,101-table sample](WSA/Finite/Common.lean), the [binary table counts](WSA/Finite/Totals.lean) and the [13,188 strict inclusions](WSA/Finite/Strict.lean). The six Python experiments can be run separately. No human peer review is claimed.

## Verify the proof

Extract the ZIP attached to the [release](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0) or the complete repository at [v1.7.0](https://github.com/alext512/word-separation-notes/tree/v1.7.0). Keep the sibling [reversal](../reversal/) directory in place. It supplies files for the build. Use Python 3.11 or later with its standard library. The checker uses fresh objects, runs one Lean worker, returns a nonzero status on failure and keeps its output on the console. Keep scratch outside the source tree. No system-wide installation is needed for the Windows route.

**Windows x86-64.** The [archive helper](../archives.py) for the earlier reversal supplement lists the 12 ZIPs and 2,661 Mathlib cache files also used here. If these are already available, skip the download. Only the explicit download command accesses the network. Start in this directory.

```powershell
$base = Join-Path $HOME 'lean-archives'
$temp = [System.IO.Path]::GetTempPath()
python -I -B -X utf8 ../archives.py reversal --list
python -I -B -X utf8 ../archives.py reversal --download $base
if ($LASTEXITCODE -ne 0) { throw 'Check the archive cache' }
python -I -B -X utf8 -u rebuild.py --archives $base --scratch $temp
if ($LASTEXITCODE -ne 0) { throw 'Proof check failed' }
```

Choose a short scratch path and allow at least 6 GiB free in addition to the archives. The script reuses the setup code for reversal to restore a fresh Lean 4.19.0, Mathlib and its packages and compile Mathlib.Computability.NFA. Its message about verifying the temporary layout only ends that setup phase. The ambiguity modules and kernel replay follow.

**Existing Lean installation.** Supply the exact Lean 4.19.0 executable, a built copy of the pinned Mathlib with dependencies in its .lake/packages directory, including the NFA module, and the [pinned Xu–Regan archive](INPUTS.md). Use actual paths in place of the capitals.

```text
python -I -B -X utf8 -u rebuild.py --lean LEAN_EXECUTABLE --mathlib MATHLIB_DIRECTORY --xu-archive DFA_ZIP --scratch TEMP_DIRECTORY
```

For an inventory check without a proof run, add the option `--check-only`. On the native route the archive alone suffices for that option. All proof runs compile the required Xu–Regan modules from the source archive. The scripts do not reuse any earlier project or reference objects.

## Expected outcome

Start at [`WSA.paper`](Reference/Natural/Paper.lean) for the two conclusions, [`WSA.Paper.costs`](Reference/Natural/Paper.lean) for the minimization over all finite state spaces and [`WSA.Paper.witnesses`](WSA/Published.lean) for actual separators with exponential ambiguity.

The [input manifest](inputs.sha256) covers the 280 local proof modules, the replay tool, its list of required dependencies and the Lean version. The [reader](rebuild.py) checks every hash and direct import, compiles all 375 modules at trust level zero and invokes [Replay.lean](tools/Replay.lean). The latter collects logical declarations and their transitive dependencies, rejects unsafe or partial proof dependencies and unexpected axioms, and replays the closure into a fresh kernel. It compares all resulting types and universe parameters. Compiler-generated implementation details are excluded from the logical roots.

The release check covered 162 named dependency checks and 62,278 declaration types. The kernel generates `Quot.mk`, `Quot.lift` and `Quot.ind` together with `Quot`. Those three operations account for the difference between the entry and type counts. Look for both the kernel acceptance and the final successful clean-build message. The [checked transcript](replay.txt) records this run. Other machines can differ in timings and the order of independent entries.

OpenAI Codex carried out the formalization and the independent release check in separate AI sessions. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized the project. Original material is dedicated under [CC0 1.0](../../LICENSE) to the extent permitted. External sources retain their own terms.
