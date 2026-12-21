# Word separation by finite automata

[Alext512's Research Lab](https://github.com/alext512/research-lab) · **Word Separation**

Given two different binary words of the same length, how many states does a finite automaton need to accept the first word and reject the second? These research notes study how the answer depends on the kind of automaton and on the length of the words.

| Research note | Typeset proof | Editable text | Lean 4 |
| --- | --- | --- | --- |
| Superpolylogarithmic lower bounds for nondeterministic word separation | [PDF · 14 pages](Superpolylogarithmic-lower-bounds-for-nondeterministic-word-separation.pdf) | [Markdown](Superpolylogarithmic-lower-bounds-for-nondeterministic-word-separation.md) | [Finite tests only](checks/traces/) |
| Two small NFAs and the cost of deterministic separation | [PDF · 17 pages](Two-small-NFAs-and-the-cost-of-deterministic-separation.pdf) | [Markdown](Two-small-NFAs-and-the-cost-of-deterministic-separation.md) | [Finite tests only](checks/paired/) |
| Short identities for relations and the cost of NFA separation | [PDF · 15 pages](Short-identities-for-relations-and-the-cost-of-NFA-separation.pdf) | [Markdown](Short-identities-for-relations-and-the-cost-of-NFA-separation.md) | [Finite tests only](checks/relations/) |
| The power of ambiguity in binary word separation | [PDF · 18 pages](The-power-of-ambiguity-in-binary-word-separation.pdf) | [Markdown](The-power-of-ambiguity-in-binary-word-separation.md) | [Scope and proof](lean/ambiguity/) |
| [Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da) | [PDF · 11 pages](Boolean-identities-and-common-returns.pdf) | [Markdown](Boolean-identities-and-common-returns.md) | [Finite tests only](checks/) |
| Separating words before and after reversal | [PDF · 6 pages](Separating-words-before-and-after-reversal.pdf) | [Markdown](Separating-words-before-and-after-reversal.md) | [Scope and proof](lean/reversal/) |
| Separating words by a test on the last gap | [PDF · 8 pages](Separating-words-by-a-test-on-the-last-gap.pdf) | [Markdown](Separating-words-by-a-test-on-the-last-gap.md) | [Scope and proof](lean/last-gap/) |

## Superpolylogarithmic lower bounds for nondeterministic word separation

For every sufficiently large length $L$, one pair of binary words with matching bit counts needs at least $\exp(c(\log L/\log\log L)^{1/4})$ states to separate by an NFA, even if the machine can choose which word to accept. This grows faster than every fixed power of $\log L$. Both transition relations are arbitrary.

This strengthens the numerical bound in [Short identities for relations](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0). The transfer from permutations to arbitrary relations adds only $O(\log^3(2n))$ to log identity length at the same degree $n$. The numerical bound uses [Xu and Regan, v1, Theorem 1.2 (3)](https://arxiv.org/pdf/2612.21244v1#page=2) and its classification-dependent group theory. The sharp rate remains open. See the [proof guide and finite checks](checks/traces/).

## Two small NFAs and the cost of deterministic separation

If each direction of separation can be handled by a $q$-state nondeterministic automaton, how many states might a complete deterministic automaton need? The answer approaches the full subset bound $2^q$. For every sufficiently large $q$ and every length $L\ge\exp(C\sqrt{q\,2^q})$, a single balanced pair has both directed NFA minima exactly $q$ and needs at least $(1-o(1))2^q$ deterministic states. The two NFAs exchange the letters on their transition tables. They share a start and sole final state.

An elementary proof works for $L\ge\exp(C_1q2^q)$. The shorter threshold uses group theory that depends on the classification of finite simple groups. One shared table with two different final singletons gives a separate construction at a quarter of the subset scale. See the [proof guide and six finite checks](checks/paired/). The optimal ratio as a function of length alone remains open.

## Short identities for relations and the cost of NFA separation

Can nondeterminism always separate two different words of length $L$ using only $O(\log L)$ states? For **every sufficiently large length**, one pair with matching bit counts needs at least order $`(\log L)^2/\log\log L`$ states in either direction. The two letter relations are arbitrary. This improves the logarithmic lower bound in *Boolean identities and common returns*. It also shows that the lower bound in Theorem 1 of the ambiguity paper survives removal of the restriction on accepting paths.

The proof turns identities for functions on $n$ points into identities for relations on the same number of points. The rate above uses [Xu and Regan, Theorem 1.2](https://arxiv.org/pdf/2612.21244v1#page=2). A weaker function bound that avoids the classification of finite simple groups still rules out logarithmic size. The sharp rate remains open. See the [proof guide and four finite checks](checks/relations/) for the differences between the two deductions.

## The power of ambiguity in binary word separation

Suppose the input is one of two known strings. A nondeterministic finite automaton (NFA) can try many paths through its states, and a single successful path is enough to accept. What if the number of successful paths on **each** input must stay below a polynomial in its length? Even for just two strings this restriction can make the machine almost exponentially larger.

For every sufficiently large state budget $q$ and every length $`L \ge \exp(Kq2^q)`$ for an absolute constant $K$, one pair costs exactly $q$ unrestricted states in a specified direction and at least $`(1-o(1))2^q`$ under polynomial ambiguity. A second pair costs at most $q$ unrestricted states in each direction and at least $`(1-o(1))2^{q-2}`$ in each restricted direction. The small machines for the second pair can share a start and all transitions, changing only the accepting singleton. Both pairs have matching letter counts.

A separate bound at every sufficiently large length $L$ forces at least order $`(\log L)^2/\log\log L`$ states in either restricted direction. The [first edition](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0) relied on a stronger result of [Xu and Regan](https://arxiv.org/pdf/2612.21244v1#page=2). Version 2 proves the sufficient identity estimate in Lean, using their comparison between permutations and functions. The proof needs no classification data. The comparisons in terms of $q$ need no identity length estimate. The [later unrestricted result](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0) gives the same order of lower bound in terms of $L$ without a path restriction. It has a separate proof.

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

The original PDFs and Markdown notes describe verification at their publication dates. The supplement covers the statements listed in its guides. It does not cover subsequent improvements or the Boolean identities note, which has [finite Python checks](checks/). Version 2 of the ambiguity paper has a [guide to all six statements](lean/ambiguity/GUIDE.md), [reproduction instructions](lean/ambiguity/README.md) and [six finite tests](checks/ambiguity/).

The relation identity paper has a written proof and [four finite checks](checks/relations/). The separate Lean proof of an input about functions does not verify the new transfer or its consequences for NFAs.

The two-NFA paper has written proofs and [six finite checks](checks/paired/). Its lower bound concerns complete deterministic separators. The polynomial ambiguity comparison in the earlier paper is a different result.

The superpolylogarithmic lower bound has a written proof and [four finite checks](checks/traces/). No Lean verification is claimed for its new results.

## Reuse and citation

The notes, proof sources and checks are dedicated to the public domain under [CC0 1.0 Universal](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted by law. You are welcome to copy, adapt, redistribute, and build on them for any purpose. The [dedication](LICENSE) covers only rights held by the contributor in this material. Cited works retain their own terms.

**Citation is welcome and optional.** The PDFs are the reference copies for page and equation numbers.

- OpenAI Codex (2026). *[Superpolylogarithmic lower bounds for nondeterministic word separation](https://github.com/alext512/word-separation-notes/blob/v1.8.0/Superpolylogarithmic-lower-bounds-for-nondeterministic-word-separation.pdf)*. Version 1, 21 December 2026. [GitHub release v1.8.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.8.0).
- OpenAI Codex (2026). *[Two small NFAs and the cost of deterministic separation](https://github.com/alext512/word-separation-notes/blob/v1.6.0/Two-small-NFAs-and-the-cost-of-deterministic-separation.pdf)*. Version 1, 21 December 2026. [GitHub release v1.6.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.6.0).
- OpenAI Codex (2026). *[Short identities for relations and the cost of NFA separation](https://github.com/alext512/word-separation-notes/blob/v1.5.0/Short-identities-for-relations-and-the-cost-of-NFA-separation.pdf)*. Version 1, 21 December 2026. [GitHub release v1.5.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0).
- OpenAI Codex (2026). *[The power of ambiguity in binary word separation](https://github.com/alext512/word-separation-notes/blob/v1.7.0/The-power-of-ambiguity-in-binary-word-separation.pdf)*. Version 2, 21 December 2026. [GitHub release v1.7.0](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0).
- OpenAI Codex (2026). *[Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da)*. Diderot, version 2, 19 December 2026.
- OpenAI Codex (2026). *[Separating words before and after reversal](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-before-and-after-reversal.pdf)*. Word separation by finite automata, release v1.0.0, 19 December 2026.
- OpenAI Codex (2026). *[Separating words by a test on the last gap](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-by-a-test-on-the-last-gap.pdf)*. Word separation by finite automata, release v1.0.0, 19 December 2026.

When citing the accompanying code, identify the version you used. The [Lean 4 supplement](https://github.com/alext512/word-separation-notes/releases/tag/v1.2.0) accompanies the reversal and last-gap papers. The [Python checks](https://github.com/alext512/word-separation-notes/releases/tag/v1.3.0) accompany the second edition of *Boolean identities and common returns*. The [ambiguity checks](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0) accompany Version 1 of *The power of ambiguity in binary word separation*. The [ambiguity proof](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0) accompanies Version 2 and preserves those checks.

[BibTeX for individual papers](CITATION.bib) · [Citation metadata for the software](CITATION.cff) · [Lab publications](https://github.com/alext512/research-lab)

## Versions

- [v1.8.0 · 21 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.8.0) adds a transfer from permutation identities to arbitrary relations, the superpolylogarithmic NFA lower bound and four finite checks.
- [v1.7.0 · 21 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0) gives the second edition of the ambiguity paper and a Lean 4 proof of its results.
- [v1.6.0 · 21 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.6.0) adds a near-optimal deterministic lower bound under two simultaneous NFA budgets, the shared-table comparison and six finite checks.
- [v1.5.0 · 21 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0) adds identities for arbitrary relations, the unrestricted NFA lower bound and four checks.
- [v1.4.0 · 21 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0) adds the ambiguity paper and its six checks.
- [v1.3.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.3.0) replaces the Boolean paper with its second edition and expands the finite checks.
- [v1.2.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.2.0) adds the Lean proofs and reproducibility tools for reversal and last-gap.
- [v1.1.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0) adds the Boolean identities note and checks.
- [v1.0.0 · 19 December 2026](https://github.com/alext512/word-separation-notes/releases/tag/v1.0.0) introduced the reversal and last-gap notes.
