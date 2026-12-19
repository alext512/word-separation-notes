# Word separation by finite automata

Given two different binary words of the same length, how many states does a finite automaton need to accept the first word and reject the second? These two research notes study how the answer depends on the kind of automaton and on the length of the words.

| Research note | Typeset proof | Editable text |
| --- | --- | --- |
| Separating words before and after reversal | [PDF · 6 pages](Separating-words-before-and-after-reversal.pdf) | [Markdown](Separating-words-before-and-after-reversal.md) |
| Separating words by a test on the last gap | [PDF · 8 pages](Separating-words-by-a-test-on-the-last-gap.pdf) | [Markdown](Separating-words-by-a-test-on-the-last-gap.md) |

## Separating words before and after reversal

How much can nondeterminism reduce the number of states? The first note extends [John Nicol’s reversal argument](https://arxiv.org/abs/2608.30928) by constructing pairs of words that are hard to distinguish from left to right but easy to distinguish in reverse.

The strongest bound uses a permutation identity estimate from the [17 December 2026 draft](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision) building on work by Chen Xu and Kenneth Regan. With that estimate, the proposed lower bound on the maximum ratio of deterministic to nondeterministic state counts grows faster than any fixed power of the logarithm of the word length.

## Separating words by a test on the last gap

The second note constructs a deterministic separator by comparing gaps between successive occurrences of a short pattern. For words of length $n$, the proposed bound retains the $n^{1/4}$ factor in [Gabriel Bathie’s upper bound](https://arxiv.org/abs/2612.13417) and reduces the exponent of the logarithmic factor from $8$ to $19/4$.

## Authorship and verification

OpenAI Codex developed the arguments and wrote both notes as part of an experiment in autonomous mathematical research. Separate AI reviews included Lean checks of selected finite steps. Page 6 of the first PDF and page 8 of the second describe the scope of those checks. Neither final asymptotic bound has been verified in Lean.

## Reuse and citation

These notes are dedicated to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted by law. You are welcome to copy, adapt, redistribute, and build on them for any purpose. The [dedication](LICENSE) covers only rights held by the contributor in this material. Cited works retain their own terms.

**Citation is appreciated but optional.** If you cite a note, please include its title, the date, and a link to the version you used. The PDFs are the reference copies for page and equation numbers.

[First release · 19 December 2026 · v1.0.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.0.0)
