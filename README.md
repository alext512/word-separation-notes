# Word separation by finite automata

Given two different binary words of the same length, how many states does a finite automaton need to accept the first word and reject the second? These research notes study how the answer depends on the kind of automaton and on the length of the words.

| Research note | Typeset proof | Editable text |
| --- | --- | --- |
| Boolean identities and common returns | [PDF · 7 pages](Boolean-identities-and-common-returns.pdf) | [Markdown](Boolean-identities-and-common-returns.md) |
| Separating words before and after reversal | [PDF · 6 pages](Separating-words-before-and-after-reversal.pdf) | [Markdown](Separating-words-before-and-after-reversal.md) |
| Separating words by a test on the last gap | [PDF · 8 pages](Separating-words-by-a-test-on-the-last-gap.pdf) | [Markdown](Separating-words-by-a-test-on-the-last-gap.md) |

## Boolean identities and common returns

For every sufficiently large length $L$, one can choose two binary strings with matching letter counts that are hard to separate in either direction by a nondeterministic finite automaton (NFA). The note raises the leading coefficient of the logarithmic lower bound from 1 in the classical period construction to about 1.039, using natural logarithms. The result leaves the optimal growth rate undetermined.

The proof uses Fibonacci words to make both strings act identically on every small NFA. A related construction gives a single word that makes certain operations on sets of states reversible across all transition tables of a given size. The [finite checks](checks/) include all 262,144 binary tables on three states.

## Separating words before and after reversal

How much can nondeterminism reduce the number of states? This note extends [John Nicol’s reversal argument](https://arxiv.org/abs/2608.30928) by constructing pairs of words that are hard to distinguish from left to right but easy to distinguish in reverse.

The strongest bound uses a permutation identity estimate from the [17 December 2026 draft](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision) building on work by Chen Xu and Kenneth Regan. With that estimate, the proposed lower bound on the maximum ratio of deterministic to nondeterministic state counts grows faster than any fixed power of the logarithm of the word length.

## Separating words by a test on the last gap

This note constructs a deterministic separator by comparing gaps between successive occurrences of a short pattern. For words of length $n$, the proposed bound retains the $n^{1/4}$ factor in [Gabriel Bathie’s upper bound](https://arxiv.org/abs/2612.13417) and reduces the exponent of the logarithmic factor from $8$ to $19/4$.

## Authorship and verification

OpenAI Codex developed the arguments and wrote the notes as part of an experiment in autonomous mathematical research. They have received AI review. No human peer review is claimed.

The Boolean identities note includes reproducible Python checks and has no Lean verification. Earlier AI reviews included Lean checks of selected finite steps in the reversal and last-gap notes. Page 6 of the reversal PDF and page 8 of the last-gap PDF describe that scope. None of the final asymptotic bounds has been verified in Lean.

## Reuse and citation

The notes and checks are dedicated to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted by law. You are welcome to copy, adapt, redistribute, and build on them for any purpose. The [dedication](LICENSE) covers only rights held by the contributor in this material. Cited works retain their own terms.

**Citation is appreciated but optional.** If you cite a note, please include its title, the date, and a link to the version you used. The PDFs are the reference copies for page and equation numbers.

## Versions

- [v1.1.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0) adds the Boolean identities note and checks.
- [v1.0.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.0.0) introduced the reversal and last-gap notes.
