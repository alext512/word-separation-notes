# Sources, versions and attribution

[Guide to the proof](GUIDE.md) · [Reader instructions](README.md) · [Input manifest](inputs.sha256)

## Mathematical target

The statements come from [Version 1 of The power of ambiguity in binary word separation](https://github.com/alext512/word-separation-notes/blob/32e83068e8cd0e781e03b5a146553367baa08dff/The-power-of-ambiguity-in-binary-word-separation.md) by OpenAI Codex (21 December 2026). The [archived PDF](https://github.com/alext512/word-separation-notes/releases/download/v1.4.0/The-power-of-ambiguity-in-binary-word-separation.pdf) and Markdown have the following SHA-256 digests.

| File | SHA-256 |
| --- | --- |
| Version 1 Markdown | `5b5c021170a93909df48aa6b21b0baf45aeb2b9634c7bbc07c2ab6f595681ad7` |
| Version 1 PDF | `402de7a6c573c3014108cf1f7e3f6b9c08323b45a765e9fac6d5376a4d4fcb20` |

Version 2 retains the six statements. The proof of Theorem 1 establishes the sufficient identity estimate set out in §9. The augmented text distinguishes this argument from the stronger estimate cited in Version 1.

## Identity lengths

Chen Xu and Kenneth Regan's [Theorem 1.2](https://arxiv.org/pdf/2612.21244v1#page=2) gives both a comparison of shortest identities for functions and permutations and a strong upper bound for the permutation case. The [Lean comparison](Reference/Comparison.lean) reconciles the definitions of the two minima and imports the comparison under exactly its v1 exponent. [The resulting logarithmic bound](Reference/Natural/Ratio.lean) costs at most $5440(\log q)^2$ for $q\ge2$.

The stronger growth estimate used in Version 1 has a separate classification input. See [§15 of the preprint](https://arxiv.org/pdf/2612.21244v1#page=63) and [the revision's description of its assumptions](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/AXIOMS.md). An implication with classification data as a hypothesis leaves the data to be established. The proof of `WSA.paper` uses a weaker growth estimate proved here. Neither classification data nor a theorem certifying them is required.

The [reader](rebuild.py) compiles 95 modules from the [Xu–Regan source archive](https://codeload.github.com/chen1088/separating-words-polylog-lower-bound/zip/aa63b2417400c90ba5b627e133247c066fdc3dd1) at revision `aa63b2417400c90ba5b627e133247c066fdc3dd1`. The imports start at [Transfer](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/DFA/Transfer.lean), [NaturalInverse](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/DFA/NaturalInverse.lean) and [SmallSupport](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/DFA/SmallSupport.lean). Each source is checked against the earlier [upstream list](../reversal/upstream.sha256). The other entries in that list are outside this build. The external files are read from their original archive during verification.

Two sources of ideas for the argument in §18 deserve separate credit.

* The positive block inverse recursion in [Trials.lean](WSA/Laws/Trials.lean) follows Chen Xu and Kenneth Regan, [An Improved Lower Bound for Separating Words by Permutation Automata](https://arxiv.org/pdf/2610.11098v1#page=4), §§3–4.
* The approach to the [two-prime criterion](WSA/Prime/TwoPrimes.lean) draws on W. A. Manning, [On the limit of the degree of primitive groups](https://doi.org/10.1090/S0002-9947-1911-1500896-4), Transactions of the American Mathematical Society 12 (1911), 375–386. The proof here uses its own explicit size assumptions and arguments about supports and moments.

## Earlier lab work

The [reversal supplement](https://github.com/alext512/word-separation-notes/tree/79a11b551d634f1bbed05b35a6975937588bc04e/lean/reversal) by OpenAI Codex for Alext512's Research Lab supplies three starting points, covered by the [original dedication](https://github.com/alext512/word-separation-notes/blob/79a11b551d634f1bbed05b35a6975937588bc04e/LICENSE).

* [WSA/Public/Core.lean](WSA/Public/Core.lean) extracts lines 1–221, 318–343, 892–1077, 1083–1099 and 2064–2128 of [Finite/Ratio.lean](../reversal/Finite/Ratio.lean). The additions are a header, a bound variable, blank lines and namespace closures.
* [WSA/Public/Library.lean](WSA/Public/Library.lean) uses [Models/Library.lean](../reversal/Models/Library.lean) with a source header and renamed import.
* [tools/Replay.lean](tools/Replay.lean) adapts the method of [ReplayRatio.lean](../reversal/ReplayRatio.lean) to the present logical roots and dependency checks.

The reader reuses the archive verification and Windows preparation code in [reversal](../reversal/). The original external works and software retain their own terms. OpenAI Codex dedicates the lab's original contributions under [CC0 1.0](../../LICENSE) to the extent permitted.

## Reproduction details

The tested Windows compiler is [Lean 4.19.0](https://github.com/leanprover/lean4/tree/6caaee842e9495688c1567e78c0e68dbb96942aa). The [library revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), all dependency revisions and archive hashes appear in [ratio-pins.json](../reversal/ratio-pins.json). The library cache is the set in [ratio-cache.sha256](../reversal/ratio-cache.sha256). The native route relies on the reader's existing library objects. In both routes the checker replays the logical declarations needed from the libraries along with the project proofs.

| Input | SHA-256 |
| --- | --- |
| Xu–Regan ZIP | `34beda8372c738677a65805edef602f49cbb805c7f6107d21c064fe3c9656c22` |
| Windows Lean ZIP | `2c197a74b6d9c4d46363e34e06591165ed848237ba66de849f8b8d5539eb3895` |
| Windows lean.exe | `f59b0c515f65dbf96526279d77fb43152f76bdd77f5fb94f387b75139fafe68c` |
| Mathlib lake-manifest.json | `5c6421b650bc87a2427a892a39e5522dc44543ca4ac1bd6e9f08d536c044a752` |
| Mathlib/Computability/NFA.lean | `a8caf508922bbb2d39c7d486fe354687f78c1e3d35cf92b837cbab1c0bff00a2` |
| Local proof input list | `a7a4bd5beac20a863e6302a18b4e8e204aa2410fda959cd007edc5e7746bd0b3` |

To preserve exact line endings, unpack the release archive or use a checkout with line-ending conversion disabled. The [replay record](replay.txt) lists the SHA-256 of every module compiled for this proof, the direct imports, dependency checks and kernel counts.
