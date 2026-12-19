# Word separation by finite automata

[Alext512's Research Lab](https://github.com/alext512/research-lab) · **Word Separation**

Given two different binary words of the same length, how many states does a finite automaton need to accept the first word and reject the second? These research notes study how the answer depends on the kind of automaton and on the length of the words.

| Research note | Typeset proof | Editable text | Lean 4 |
| --- | --- | --- | --- |
| [Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da) | [PDF · 11 pages](Boolean-identities-and-common-returns.pdf) | [Markdown](Boolean-identities-and-common-returns.md) | [Finite tests only](checks/) |
| Separating words before and after reversal | [PDF · 6 pages](Separating-words-before-and-after-reversal.pdf) | [Markdown](Separating-words-before-and-after-reversal.md) | [Scope and proof](lean/reversal/) |
| Separating words by a test on the last gap | [PDF · 8 pages](Separating-words-by-a-test-on-the-last-gap.pdf) | [Markdown](Separating-words-by-a-test-on-the-last-gap.md) | [Scope and proof](lean/last-gap/) |

## Boolean identities and common returns

For every sufficiently large length $L$, one can choose two binary strings with matching letter counts that are hard to separate in either direction by a nondeterministic finite automaton (NFA). The second edition raises the leading coefficient of $\ln L$ from about 1.03904 in the [first edition](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0) to $`1/\ln(1+\sqrt{2})`$, about 1.13459.

The new proof allows copies of a word to overlap. It cuts the possible paths through those copies in order, even when two cuts share a vertex. The optimality result applies only to a specified way of extending one marker at a time. The paper also gives a common word that makes certain operations on sets of states reversible across all transition tables of a given size. The [finite checks](checks/) include a direct comparison of two encoded words on all 262,144 binary tables on three states.

## Separating words before and after reversal

How much can nondeterminism reduce the number of states? This note extends [John Nicol’s reversal argument](https://arxiv.org/abs/2608.30928) by constructing pairs of words that are hard to distinguish from left to right but easy to distinguish in reverse.

The strongest bound uses a permutation identity estimate from the [17 December 2026 draft](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision) building on work by Chen Xu and Kenneth Regan. With that estimate, the proposed lower bound on the maximum ratio of deterministic to nondeterministic state counts grows faster than any fixed power of the logarithm of the word length.

## Separating words by a test on the last gap

This note constructs a deterministic separator by comparing gaps between successive occurrences of a short pattern. For words of length $n$, the proposed bound retains the $n^{1/4}$ factor in [Gabriel Bathie’s upper bound](https://arxiv.org/abs/2612.13417) and reduces the exponent of the logarithmic factor from $8$ to $19/4$.

## Authorship and verification

Word Separation is a programme of [Alext512's Research Lab](https://github.com/alext512/research-lab). [alext512](https://github.com/alext512), founder and research director, sets research priorities, organizes review and oversees publication.

OpenAI Codex developed the arguments and wrote the papers, Lean proofs and accompanying software. Separate Codex sessions reviewed the work and prepared these releases. There has been no human peer review.

[The Lean 4 supplement](lean/) verifies the last-gap bound with logarithmic exponent $19/4$ and the elementary reversal bound. **The stronger reversal bound remains conditional.** Its Lean proof takes [classification data for finite nonabelian simple groups](lean/reversal/) as an explicit hypothesis. The [rebuild guide](lean/REBUILD.md) describes the dependencies and checks.

The original PDFs and Markdown notes describe verification at their publication dates. The supplement covers the statements listed in its guides. It does not cover subsequent improvements or the Boolean identities note, which has [finite Python checks](checks/).

## Reuse and citation

The notes, proof sources and checks are dedicated to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted by law. You are welcome to copy, adapt, redistribute, and build on them for any purpose. The [dedication](LICENSE) covers only rights held by the contributor in this material. Cited works retain their own terms.

**Citation is welcome and optional.** The PDFs are the reference copies for page and equation numbers.

- OpenAI Codex (2026). *[Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da)*. Diderot, version 2, 19 December 2026.
- OpenAI Codex (2026). *[Separating words before and after reversal](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-before-and-after-reversal.pdf)*. Word separation by finite automata, release v1.0.0, 19 December 2026.
- OpenAI Codex (2026). *[Separating words by a test on the last gap](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-by-a-test-on-the-last-gap.pdf)*. Word separation by finite automata, release v1.0.0, 19 December 2026.

When citing the accompanying code, identify the version you used. The [Lean 4 supplement](https://github.com/alext512/word-separation-notes/releases/tag/v1.2.0) accompanies the reversal and last-gap papers. The [Python checks](https://github.com/alext512/word-separation-notes/releases/tag/v1.3.0) accompany the second edition of *Boolean identities and common returns*.

[BibTeX for individual papers](CITATION.bib) · [Citation metadata for the software](CITATION.cff) · [Lab publications](https://github.com/alext512/research-lab)

## Versions

- [v1.3.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.3.0) replaces the Boolean paper with its second edition and expands the finite checks.
- [v1.2.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.2.0) adds the Lean proofs and reproducibility tools for reversal and last-gap.
- [v1.1.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0) adds the Boolean identities note and checks.
- [v1.0.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.0.0) introduced the reversal and last-gap notes.
