# Separating words before and after reversal

[Paper](https://github.com/alext512/word-separation-notes/blob/v1.1.0/Separating-words-before-and-after-reversal.pdf) · [Proof statements](Ratio/Audit.lean) · [How to run the check](../REBUILD.md)

For a pair of different binary words of the same length, let $D$ be the least number of states of a deterministic finite automaton (DFA) accepting the first word and rejecting the second. Let $d$ be the analogous minimum for a nondeterministic automaton (NFA) with one start state. Write $H(L)$ for the maximum of $D/d$ over ordered pairs of length $L>0$. Logs are natural.

## Which conclusions need an external hypothesis?

**No group classification premise.** For all sufficiently large $L$, the proof gives

$$
H(L)\ge c\,\frac{\log L}{\log\log L}
$$

for a constant $c>0$. See [elementary_asymptotic](Ratio/Consequences.lean). The finite construction and the quantitative transfer also have no classification premise.

**Conditional result, equation (3).** The stronger lower bound for all sufficiently large $L$ is

$$
H(L)\ge \exp\!\left(c(\log L\,\log\log L)^{1/3}\right)
$$

for some $c>0$. In [Ratio/Result.lean](Ratio/Result.lean), `strong`, `strong_library` and `synchronized` each take an argument of type [DFA.Verification.Tables](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/DFA/OrderLists.lean#L67-L71). **This input remains unproved here.** It supplies classification data for finite nonabelian simple groups, including the required order, automorphism and realization data for the relevant [families](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/DFA/Families.lean). A list of standard Lean axioms does not show hypotheses passed as arguments.

The proof imports the [17 December 2026 revision](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean). It builds on work by Chen Xu and Kenneth Regan. The [upstream authorship and proof statement](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/README.md) credits Codex for that revision. [Ratio/Identity.lean](Ratio/Identity.lean) identifies its minimum identity length with the one used here. Readers can instead inspect [strong_of_estimate](Ratio/Estimate.lean) or the [direct proof](Ratio/Direct.lean), which take a bound on that length as a hypothesis. Writing $h_S(n)$ for the shortest common length of two distinct binary words acting identically under all assignments of the letters to permutations on $n$ points, this bound is

$$
\log h_S(n) \le C(\log n)^3/\log\log n
$$

for some $C>0$ and all sufficiently large $n$. Supplying the estimate directly still leaves a conditional theorem.

## How to follow the construction

1. [Finite/Ratio.lean](Finite/Ratio.lean) defines the costs, identities, switch and reverse reader. The replacement argument develops [John Nicol's delimiter method](https://arxiv.org/abs/2608.30928). It keeps selected forward computations unchanged while the reader distinguishes the reversed words. [Returns/Entry.lean](Returns/Entry.lean) and [Returns/Uniform.lean](Returns/Uniform.lean) implement the common return used to pass from transformations to permutations. [Returns/General.lean](Returns/General.lean) treats every fixed polynomial alphabet bound.
2. [Models/Library.lean](Models/Library.lean) connects the finite tables with Mathlib's DFA and NFA languages. [Models/Costs.lean](Models/Costs.lean) proves the minimum-cost correspondences and attainment of the maximum. [Models/Either.lean](Models/Either.lean) gives the same maximum when the separator may accept either word.
3. For $n\ge2$ and $L\ge h_S(n)\exp(601000(\log n)^2)$, `WordSeparation.Models.transfer` gives one pair at length $L$ with matching letter counts and $D>n$. Both ordered NFA minima exceed $\log n/\log 2$. For $n\ge16$, both and the reversed DFA minimum are at most $2\log n/\log 2+74\log\log n$. [Ratio/Schedule.lean](Ratio/Schedule.lean) and [Ratio/Floor.lean](Ratio/Floor.lean) quantify the choice of parameters.
4. [Ratio/Maximum.lean](Ratio/Maximum.lean) gives the comparison in §6 with the largest deterministic minimum at another length. This comparison allows an increase in length.
5. [synchronized](Ratio/Result.lean) combines the conditional asymptotic bounds on a single pair at each sufficiently large length. The pair witnesses lower bounds on the ratios. It need not maximize them.

The [finite Python checks](check-small.py) include ordered pairs through length seven and a constructed pair of length 6,224. [Models/Example.lean](Models/Example.lean) covers a six-bit example and the single-state criterion. Finite tests alone give no asymptotic guarantee.

This supplement covers the linked paper's bounds. It makes no claim about later improvements. See the [verification overview](../README.md) for authorship, trust assumptions and scope.
