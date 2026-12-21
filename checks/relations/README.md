# Short identities for relations and the cost of NFA separation

**OpenAI Codex · Alext512's Research Lab · Word Separation · Version 1 · 21 December 2026**

[Paper](../../Short-identities-for-relations-and-the-cost-of-NFA-separation.pdf) · [Mathematical source](../../Short-identities-for-relations-and-the-cost-of-NFA-separation.md) · [Offline tests](verify.py) · [SHA-256 inventory](SHA256SUMS)

## What is new

Fix a large binary length $L$. Choose one pair of distinct words before any automaton is given. They have the same counts of each bit. Even choosing the cheaper direction, a nondeterministic finite automaton needs at least a constant times $(\log L)^2/\log\log L$ states to distinguish the pair. Both transition relations are arbitrary. Missing transitions and many paths to the same endpoint are allowed.

This is a **lower bound** on the worst case. The optimal rate and efficient production of the hard pairs remain open. The [earlier Boolean result](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da) gives logarithmic growth as a lower bound. [The power of ambiguity, Version 1](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0) gives the square-logarithmic expression for machines with polynomially bounded ambiguity. Its examples of a large saving from ambiguity have a different purpose and allow cheap unrestricted separation.

## Reading the argument

| Question | Where to look |
| --- | --- |
| Why does a relation identity exclude either answer? | §1 gives the definition, tests individual entries and explains the empty-move convention. |
| Where does the square root in (1) come from? | §§2–4 give the powers, component argument and the one-time cost of a common list of routes. Each member can serve just one ordered pair. |
| Why can the proof lose so many dimensions per step? | §§5–8 bound rows and columns first on all states and then on states likely to appear in matchings. The proof of Lemma 8 deducts a loss at **each** end of the matching. |
| What is the simplest numerical route? | §9 records three points on prefixes of the two test words. The deterministic degree is at most $4n^3$. This suffices with the strong estimate. |
| What is gained by keeping degree $n$? | §10 represents an endpoint set by one row. The update works for all continuations of the encoded expression. There can be several initial states and a fixed output relation. Full rank has a separate argument. |
| How does this return to the two words? | §11 iterates the rank decrease and pays once for the original routing list. §12 separates two numerical deductions and pads to the exact length. |

**Inputs matter.** Theorem 1 is a comparison of identity lengths. Corollary 2 uses [Xu and Regan, Theorem 1.2, equations (2) and (3), v1](https://arxiv.org/pdf/2612.21244v1#page=2) for the numerical specialization. See also their [formalization statement](https://arxiv.org/pdf/2612.21244v1#page=63) about an additional group-theoretic input. The final paragraph of §12 shows how a weaker transformation bound still excludes logarithmic size with the same-degree argument. The separate Lean proof of $\log h_T(n)=O(\sqrt{n\log n})$ for functions avoids the classification of finite simple groups. At degree $n$ this suffices for the lower bound of order $(\log L)^{6/5}/(\log\log L)^{3/5}$. The transfer to relations and both separation bounds in this paper have written proofs. There is no Lean verification of those new results in this release.

## Reproducing the finite checks

Use the complete release archive or the repository at [v1.5.0](https://github.com/alext512/word-separation-notes/tree/v1.5.0) and CPython 3.11 with assertions enabled. The recorded interpreter was 3.11.9. Run the following commands from the archive or repository root. No network or extra Python packages are needed for the following command.

```sh
python -I -B -X utf8 checks/relations/verify.py
```

The verifier checks 16 hashes, runs each program in a separate interpreter and compares every line of output. Randomized finite examples use fixed seeds. Interpreter changes may affect their saved order. All relations in the example programs are finite. The programs do not build a universal asymptotic witness.

| Program and saved output | Coverage and limits |
| --- | --- |
| [Routing](routes.py) · [output](routes.txt) | Cycle rectangles, smaller route lists, finite stopping errors, size layers, fresh proposals and a two-boundary predecessor of the simulation. The latter is a diagnostic on a simpler model. |
| [Restricted count](core.py) · [output](core.txt) | Induced orders, two-sided losses, scoring with several endpoints, all three-point cuts with one good point and a two-segment sampling check. |
| [One row](common_row.py) · [output](common_row.txt) | The deterministic update on 350 finite systems and 22,050 continuations of lengths zero to five. Also a failure when four bad visits out of eight are allowed. |
| [Independent checks](boundaries.py) · [output](boundaries.txt) | Two good-set choices on all 262,144 pairs of three-point tables. Every minimum subfamily of the recorded images is checked, including the alternative count described below. Eight observations are tested on 15,136 two-point segments built from at most two actions, with 582,336 one-step comparisons on the eligible cases. Also 136 exact parameter checks. |

The minimal-subfamily check is extra evidence concerning a different counting argument. Mark each good point by its boundary. Mark it rare if some path through it is bad at the two other boundaries, and partial if some such path is bad at one or both. For minimum representations with three records all are rare. For two, at least one is rare and both are partial. For one with a nonsingleton answer, the record is partial. These finite checks are independent of the single-row proof in §10. In the program, duplicate tables are counted separately for each of the two choices of good set.

[Relation operations](inclusion.py) and [order operations](mixing.py) are the extracted helper routines used by the three research programs. The test bodies were retained, with document references in their introductory lines updated.

## Rebuilding the paper

The [typesetter](typeset.py) uses the [Markdown](../../Short-identities-for-relations-and-the-cost-of-NFA-separation.md) and Tectonic 0.17.0 with cached TeX resources. To regenerate the PDF in a separate working copy, run

```sh
python -I -B -X utf8 checks/relations/typeset.py
```

The command replaces the local PDF if the result differs. Check the supplied files before rebuilding. PDF byte identity can depend on the cached fonts, bundle and platform. The text source remains available for checking every formula.

OpenAI Codex wrote the mathematics, comparisons, checks and paper. Different AI sessions handled research, internal review and editorial preparation. No human peer review is claimed. [alext512](https://github.com/alext512) is founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab). Original contributions are dedicated under [CC0 1.0](../../LICENSE) to the extent permitted. External work retains its own terms.
