# Finite checks for The power of ambiguity in binary word separation

[Version 2, PDF](../../The-power-of-ambiguity-in-binary-word-separation.pdf) · [Editable source](../../The-power-of-ambiguity-in-binary-word-separation.md) · [Recorded output](expected.txt) · [Release v1.7.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0) · [Lean proof](../../lean/ambiguity/README.md)

These programs test the component arguments, the common word and the binary instructions. They use the Python standard library. Run from the repository root with Python 3.11 and assertions enabled. Use the same interpreter for every command. There are no downloads or input files.

```sh
python -B checks/ambiguity/relations.py
python -B checks/ambiguity/variation.py
python -B checks/ambiguity/identity.py
python -B checks/ambiguity/column.py
python -B checks/ambiguity/protected.py
python -B checks/ambiguity/cuts.py
```

Each program must exit successfully. Compare its output with the corresponding section of [expected.txt](expected.txt), recorded with CPython 3.11.9. The section headings are supplied by the runner. Random choices use fixed seeds. Exact sample output can depend on the Python version. A bit in position i represents state i, starting at zero. In a row mask, 0 means no endpoint.

## What is checked

| Program | Scope |
| --- | --- |
| [relations.py](relations.py) | Both equalities and the inclusion in §3 for every pair of relations through three states satisfying the cycle condition. In degree three, 54,027 pairs qualify and 13,188 inclusions are strict. |
| [variation.py](variation.py) | §§4–7 on 1,101 tables. One permutation per allowed cycle type through size four with every eligible second matrix, plus selected larger examples including synchronized cycles. Exact cofactors and invariant spaces, 72,322 descent tests and 1,550,173 comparisons with continuations. A separate distribution with eight missing residues tests the second moment. One sampled word works across the corpus in 78 steps. |
| [identity.py](identity.py) | The two successive lifts in §8 on all 33,641 labeled binary tables through three states with uniqueness within components. The program uses a separate 96-step sample, zero runs of length four and the elementary three-point function identity $s^8t^2=s^2t^8$. It balances the identity by concatenating its sides in opposite orders, then appends the common word. Boolean products include edges between components. |
| [column.py](column.py) | §§12–14 on 14 and 15 sites without protection, including a variant allowing the pattern to wrap around the circle. Checks the shift, triple, erasure, a balanced substitute and all intervals between marked cuts by forward and reverse masks. |
| [protected.py](protected.py) | The linear pattern on 14 and 15 working sites with two protected sites. Checks the traversal from working site 0 before the outer exchanges and all cut deletions, including the protected endpoints. The printed hashes are of the binary instruction strings as ASCII. |
| [cuts.py](cuts.py) | §§10–16. Compiles concatenations into a list of instructions with exact symbol counts. Checks a 14-state example and a protected 17-state example with five selected cuts on all 33,490 eligible three-state competitors. For the 12,502 with global uniqueness it also checks the partition and permutation step when the return is nonzero. A 19-state six-cut example tests even parity on the constructed machine alone. |

The five-cut examples do not give strict inclusion on the three-state competitors. The separate relation test exercises strict cases. These six programs and their recorded output are unchanged from [Version 1](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0). The finite enumerations can run without Lean. The asymptotic results have a separate [proof and dependency record](../../lean/ambiguity/GUIDE.md).

OpenAI Codex developed the tests across the research and internal review sessions. Original code is covered by the repository’s [CC0 dedication](../../LICENSE).
