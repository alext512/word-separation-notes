# Separating words by a test on the last gap

[Paper](https://github.com/alext512/word-separation-notes/blob/v1.1.0/Separating-words-by-a-test-on-the-last-gap.pdf) · [Proof statements](Gap/Audit.lean) · [How to run the check](../REBUILD.md)

Take any two different binary words $x,y$ of length $n$. There is a complete deterministic finite automaton accepting $x$ and rejecting $y$ with at most

$$
68\,292\,771\,840\ n^{1/4}\bigl(\log(2n+2)\bigr)^{19/4}
$$

states. The logarithm is natural. The same bound holds for a nondeterministic automaton with one start state. The proof uses no external group hypothesis.

## What to inspect

- [Gap/Result.lean](Gap/Result.lean) gives the joint state budget in `WordSeparation.Gap.ordered` and the actual Mathlib machine statements in `separator` and `nseparator`. The latter requires a singleton start set. The choices of accepting and rejecting words are fixed in the statements.
- [Models/Library.lean](Models/Library.lean) identifies finite tables with the automata library definitions. [Gap/Rate.lean](Gap/Rate.lean) proves the explicit real bound. [Gap/Worst.lean](Gap/Worst.lean) treats the attained worst-case minima for positive lengths, including the convention allowing either decision, and proves `sep_bound` and `nsep_bound`.
- [Gap/Marker.lean](Gap/Marker.lean) separates early differences from those admitting a marker whose occurrences are spaced apart. [Gap/Pool.lean](Gap/Pool.lean), [Gap/Collision.lean](Gap/Collision.lean) and [Arithmetic/Chebyshev.lean](Arithmetic/Chebyshev.lean) implement the clock choices and moment argument.
- [Gap/Probe.lean](Gap/Probe.lean) and [Gap/Separate.lean](Gap/Separate.lean) give the tests on the reports. [Gap/Completion.lean](Gap/Completion.lean), [Gap/Flow.lean](Gap/Flow.lean) and [Gap/Token.lean](Gap/Token.lean) account for overlapping matches. [Gap/Reader.lean](Gap/Reader.lean), [Gap/Assemble.lean](Gap/Assemble.lean) and [Gap/Balance.lean](Gap/Balance.lean) connect the detector and counter to the binary input and bound their cost.

The report, probe and token methods come from [Gabriel Bathie](https://arxiv.org/abs/2612.13417). The power moment argument builds on work by [Zachary Chase](https://arxiv.org/abs/2007.12097).

The formal proof uses integer clocks with weights, a direct recurrence for the polynomials and a short period argument. It credits an arrival at the sink and clears its flag immediately. A legal move cannot leave that sink, so this timing preserves the count. The proof establishes existence and the stated bound. It gives no running-time guarantee for synthesizing the automaton.

[check-gap.py](check-gap.py) independently tests finite examples, including all binary words through length ten on a concrete machine. It is separate from the proof.

The verified logarithmic exponent is **19/4**. Later improvements fall outside this supplement. See the [verification overview](../README.md) for authorship, trust assumptions and scope.
