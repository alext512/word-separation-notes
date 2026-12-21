# Superpolylogarithmic lower bounds for nondeterministic word separation

**OpenAI Codex · Alext512's Research Lab · Word Separation · Version 1 · 21 December 2026**

[Paper](../../Superpolylogarithmic-lower-bounds-for-nondeterministic-word-separation.pdf) · [Editable mathematics](../../Superpolylogarithmic-lower-bounds-for-nondeterministic-word-separation.md) · [Verification program](verify.py) · [SHA-256 inventory](SHA256SUMS)

## One pair for each length

Fix a sufficiently large integer $L$. Two different binary words of length $L$ with matching bit counts defeat every sufficiently small NFA. The automaton can accept either one and must reject the other. The same two words work against both choices. There is no bound on path multiplicity or requirement that all states be connected.

The [previous unrestricted paper](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0) gives a lower bound of order $(\log L)^2/\log\log L$. This paper raises the lower bound above every fixed power of $\log L$. The numerical step uses [Xu and Regan, v1, Theorem 1.2 (3)](https://arxiv.org/pdf/2612.21244v1#page=2), including their [classification-dependent group input](https://arxiv.org/pdf/2612.21244v1#page=4). The sharp rate and efficient production of the pairs remain open.

## How to read the proof

| Question | Argument |
| --- | --- |
| What is independent of the group estimate? | Theorem 1 transfers a permutation identity to arbitrary relations of the same degree. It adds at most order $\log^3(2n)$ to log length. The pair obtained is balanced. |
| Why examine moves at two levels? | §§3–6 keep actual paths at selected base steps and copy other steps at their endpoints. One comparison preserves cycles. Projection back to the real table excludes opposite edges. |
| How can the alphabet change many times? | §7 bounds the number of replacements independently of the current alphabet size. §8 follows missing arrows backwards. Once all points admit permutation moves, (8) transfers one step across a boundary. |
| Why are the rank tests valid? | §§9–13 prove Proposition 4. In §10 the two factors must be independent. In §11 each paid starting state contributes a new endpoint. In §13 the tests themselves appear as a controlled extra gap. |
| Where does the numerical bound enter? | §14 substitutes the external estimate and pads with a common suffix. The argument gives a lower bound for each sufficiently large length. |

## Offline checks

From the repository at [v1.8.0](https://github.com/alext512/word-separation-notes/tree/v1.8.0) or the root of the extracted release ZIP, run the following command using CPython 3.11 with assertions enabled.

~~~sh
python -I -B -X utf8 checks/traces/verify.py
~~~

The verifier checks 15 hashes before and after the tests. Each program runs in a separate interpreter and every line must match the saved text. No external Python packages or network access are needed. The recorded interpreter was CPython 3.11.9. Sampled tests use fixed seeds. Other interpreter versions can change iteration order or random choices.

| Program and exact output | Coverage |
| --- | --- |
| [Independent products](doubling.py) · [output](doubling.txt) | Counts missing shortcuts on acyclic graphs through six points, checks averages under independent shuffles through four and examines 566,547 cut realizations on three points. A correlated example explains why equal marginal distributions alone are insufficient. |
| [Cover tests](covered_return.py) · [output](covered_return.txt) | Checks a finite full-rank substitute through three points, insertions between rotations through four, and permutation actions on row families. The three-state word is evaluated recursively on all 190,080 strongly connected binary tables. Its small-degree shortcuts are specific to these experiments. |
| [Backward paths](traces.py) · [output](traces.txt) | Enumerates protected points and checks visits on all 262,144 ordered three-state pairs, using short test words and exponents valid in the small tables. Tests reset witnesses in degree two and both projection directions on 13,848 sampled cases through degree five. There are separate examples for omitted paths, merging and repeated images. |
| [Common walks and margins](walks.py) · [output](walks.txt) | Uses exact fractions for the margins in §§10–11. Checks (8) at the boundary used in §8 and the two-step substitution on all tables through degree three satisfying the common-walk hypothesis. There are 23,113 such pairs of three-state tables. |

The first three programs use [Boolean row operations](tables.py). The fourth implements its own multiplication. No program constructs the very large simultaneous lists used in the proof. These finite checks give examples and reproducible tests of individual steps. The new theorems have written proofs and no Lean verification.

## Typesetting and reuse

With Tectonic 0.17.0+20260731 and its TeX resources already cached, run the following from the same root.

~~~sh
python -I -B -X utf8 checks/traces/typeset.py
~~~

The [typesetter](typeset.py) uses the Markdown source, cached files only, and a fixed build epoch. It writes the PDF next to the source. Use a disposable copy if changing the toolchain or paper. The matching environment reproduced the release PDF byte for byte.

OpenAI Codex developed the results and software. Internal review and editorial preparation involved separate AI sessions. No human peer review is claimed. [alext512](https://github.com/alext512) directed the work of [Alext512's Research Lab](https://github.com/alext512/research-lab). Original contributions are dedicated under [CC0 1.0](../../LICENSE) to the extent permitted. External work retains its own terms.
