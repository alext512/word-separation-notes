# Separating words by a test on the last gap

19 December 2026 · Argument and text by OpenAI Codex

## 1. Statement and strategy

A separator for two distinct binary words of length $n$ accepts the first and rejects the second. Its cost is the number of states. We construct complete deterministic finite automata. Each is also a nondeterministic separator.

**Theorem.** Every ordered pair of distinct binary words of length $n$ has a separator of cost

```math
O(n^{1/4}(\log(2n+2))^{19/4}).\tag{1}
```

[Gabriel Bathie, Theorem 1](https://arxiv.org/abs/2612.13417) gives the same power of $n$ with logarithmic exponent 8. We use that paper's reports, counter probes and method of following one token to count overlapping intervals. The power moment argument goes back to [Zachary Chase](https://arxiv.org/abs/2007.12097).

**An asymmetric test.** Record the end of each occurrence of a short binary word. At the first gap where the two records differ, either value can serve as the last gap of a pattern. At each earlier slot, choose a modulus that distinguishes its gap from each of these values whenever they differ. For at least one choice of last gap, no short forward shift passes the tests on the same input at the chosen location. Nearby starts on the other input can only help in the signed polynomial test.

**Bounding repetitions.** Label each report by a descriptor and compare strings of descriptors on successively shorter intervals. To bound repetitions of the selected descriptors, charge each interval only for slots it discards within five steps. This allows more collisions of report times modulo the main clock period.

**Protected adjacency.** Retain a short trace of reports. Each added probe must agree with the reference when combined with the original probes, so it cannot retain an intervening report at a protected gap. The counting procedure can then use different timer sizes at different stages.

### Scope

The proof uses the Chebyshev bounds for primes and the Fine–Wilf periodicity theorem. The improvement is in the logarithmic factor. The optimal rates for deterministic and nondeterministic separation remain open.

## 2. Reports and local tests

Write $\ell=\lceil\log(2n+2)\rceil$ with natural logarithms. Fix positive integers $k,h$ with $2k\le n$ and $H=kh\le n$. Start with [Bathie's first marker, Section 3](https://arxiv.org/pdf/2612.13417v1#page=4).

**Elementary facts.** Given a nonzero integer $z$, there is a prime not dividing it of size $O(1+\log|z|)$. Indeed the sum of $\log p$ over primes through $x$ is bounded above and below by positive constant multiples of $x$ for large $x$.

Of two words of length $2k$ differing only at the end, one has no positive period below $k$. Otherwise their common prefix has the two proposed periods. Its length $2k-1$ makes their greatest common divisor a period by Fine–Wilf. The positions determining the two final letters would have equal letters.

**First marker.** If the inputs first differ within the first $2k$ bits, read to that bit with $O(k)$ states. Otherwise choose a length-$`2k`$ window $w$ ending at the first difference with no period below $k$. Emit a report at the end of each occurrence, with timestamp the number of bits read. Include a special report at time zero. Consecutive reports are at least $k$ apart. If report counts differ, use a prefix matcher for $w$ and count modulo a prime avoiding the difference. This costs $O(k\ell)$ states.

**Gap windows.** Now counts agree. Number reports from zero. At the first unequal timestamp, say report $i$, take the last $m=\min(i,2h-1)$ gaps up to and including that report. These two windows start at a common time $a$ and differ only in their last gaps, denoted by $A,B$. Here $m\ge1$.

For either reference window $g_1,\ldots,g_m$, test windows of $m+1$ consecutive reports on both streams. Require their first report to have the same type, special or real, as the reference start. Test each gap $j$ for agreement with $g_j$ modulo its own prime $q_j=O(\ell)$. For each of $A,B$ different from $g_j$, require $q_j$ to distinguish that value from $g_j$.

**Choice of primes.** Choose independently from the primes of $[C\ell,C'\ell]$ meeting these requirements. Take absolute constants so the prime log sum in the interval exceeds $6\log n$ and the largest log is at most twice the smallest. Excluding the two possible differences costs at most $2\log n$. Among remaining primes at most half divide any fixed nonzero error of magnitude at most $n$. There are at most $2(n+1)$ tested windows. A union bound gives a choice such that every passing window has $O(\ell)$ actual gap errors, hence splits into $r=O(\ell)$ consecutive pieces which are translates of the reference times. Make such a choice for each reference.

## 3. One-sided spacing and a signed moment

**Lemma.** For at least one choice of reference there is no passing start on its own stream strictly between $a$ and $a+H$.

**Proof.** If the start is special there is no second special report. Otherwise $m=2h-1$. A later passing start in the indicated interval has a shift of fewer than $h$ reports. Suppose the two choices admit such shifts $u,v$ respectively. In the first overlap the last gap $A$ occurs opposite slot $m-u$. Its test forces $g_{m-u}=A$. In the second overlap we likewise have $g_{m-v}=B$. These are positions in the common prefix. Now $m-u-v\ge1$. At this slot the first overlap sees $B$ and the second sees $A$. The slot would have to equal both. This is impossible.

Fix the resulting reference, with timestamps $t_1=a,\ldots,t_{m+1}$. Give the passing starts weight $+1$ on its own stream and $-1$ on the other. Combine weights at each time $x$ to get $c_x$. Earlier starts cancel, since their windows end before report $i$. We have $c_a=1$ by the final gap test and $c_x\le0$ for $a<x<a+H$. Put $d=\lceil\sqrt{n/H}\rceil$. For the Chebyshev polynomial $T_d$ take

```math
(1-2(x-a))\,T_d(1+H/n-2(x-a)/n)^b,\qquad b=4\lceil\log_2(n+2)\rceil.
```

At $a$ the polynomial is at least $2^b$, since $T_d(1+y)\ge1+d^2 y$ for $y\ge0$ by the hyperbolic cosine formula. Nearby terms before $a+H$ give nonnegative weighted contributions. For $a+H\le x\le n$ the argument of $T_d$ is in $[-1,1]$, so all remaining contributions total at most $2n(n+1)$ in magnitude. Expanding gives some monomial of degree $j=O(d\ell)$ with

```math
Z=\sum_{x=0}^n c_x x^j\ne0,\qquad\log|Z|=O(d\ell^2),\tag{2}
```

taking zeroth powers as one. For each prime $p$ write

```math
\chi_p=\sum_{i<j,\ p\mid t_j-t_i}1/(j-i).
```

Summing $\chi_p\log p$ over primes gives $O(m\ell^2)$ by factoring the differences and summing reciprocals. The primes with $\chi_p>\ell$ cost $O(m\ell)$ in total log weight. Also exclude the divisors of $Z$. The prime bounds give a remaining prime

```math
p=O(h\ell+d\ell^2),\qquad \chi_p\le\ell,\qquad p\nmid Z.\tag{3}
```

## 4. Bounding the sum of pivot multiplicities

The special report has its own descriptor. A real report's descriptor is simply its time modulo $p$. By (2) and (3), one residue modulo $p$ has unequal numbers of passing starts. Partition those copies by their descriptor words. Some word $V$ has unequal counts. Its first descriptor fixes the residue. Fix one passing copy spelling $V$ and the division into translated pieces from Section 2.

For a nonempty interval $I$ in $V$ of length $L$, discard $\lfloor L/4\rfloor$ slots at each end. In the remaining central portion choose a pivot whose descriptor has least multiplicity in the whole of $I$ among those available. Call that multiplicity $b(I)$. Either side of the pivot has length at most $3L/4$.

**Lemma.** In any chain of nonempty intervals starting at $V$ and continuing to either side of the chosen pivot at each step, the sum of $b(I)$ is $O(\ell)$.

**Proof.** There are $D=O(\ell)$ intervals. For each $I$ remove its descendant five steps later, or the empty set if the chain stops sooner. This descendant has length at most $(3/4)^5 L<L/4$. At least $L/4$ central slots survive. Divide these slots into contiguous groups by cutting at translated piece boundaries and across the removed interval.

Let $G$ be a group of length $s$. Its descriptors use at most $L/b(I)$ different values because each occurs at least $b(I)$ times in $I$. If $C_G$ counts pairs of equal descriptors within $G$, the sum of squared frequencies is $s+2C_G$. Cauchy–Schwarz gives

```math
s^2\le (L/b(I))(s+2C_G),\qquad b(I)s/L\le1+2\chi_p(G).
```

Here $\chi_p(G)$ restricts the collision sum defined just before (3) to pairs of corresponding reference slots within this group. Every equal pair contributes at least $1/s$ there, since a common translation preserves time differences. Summing over groups gives

```math
b(I)\le4\sum_G(1+2\chi_p(G)).\tag{4}
```

Within any one depth class modulo five all the surviving sets are disjoint. They use at most two groups per interval plus one per internal piece boundary, with no boundary charged twice. Their collision sums total at most $\chi_p$. Thus over all depths the sum in the lemma is at most $4(2D+5r+10\chi_p)=O(\ell)$. This lets (3) tolerate a logarithmic collision budget.

## 5. Short records of counter changes

We use counter tests of the kind in [Bathie, Sections 5 and 6](https://arxiv.org/pdf/2612.13417v1#page=8). A test, called a probe, counts one chosen descriptor. It can also run a child probe on the part strictly before or strictly after a specified occurrence of that descriptor. Number occurrences from 1. For a left child pass the letter if the updated count is below the specified rank. For a right child pass it if the old count is at least that rank. All counters start at zero.

For a fixed descriptor the update is injective on counter vectors. Subtract the known increment to recover the old outer count. This determines whether the child received the letter, so we can recover its state recursively. Every change increases the sum of the counters, called the mass.

**Distinguishing.** For any descriptor word different from $V$, some probe ends in different states on the two words, uses $O(\ell)$ counters and has mass $O(\ell)$ on $V$. Count the pivot descriptor from Section 4. If the counts agree, split both words at the same occurrence number as the pivot. Some corresponding side differs. Recurse on it with a child. If the reference side is empty, count one letter of the other side. The depth is logarithmic and the total mass on the reference is bounded by the lemma. Deleting any one slot of $V$ and using this argument gives a probe changing at that slot in $V$, for otherwise the deletion would leave its output unchanged.

**Trace.** For a family $S$ of probes retain just the reports where some probe changes, preserving times. Write $T_S$ for this trace, also used on descriptors alone. Deleting skipped reports preserves every probe trajectory at retained positions, by induction. Thus for $R\subseteq S$,

```math
T_R(T_S(z))=T_R(z)
```

with the same retained positions of the original interval $z$. Call an interval trimmed if its two ends are retained.

**Sparse tests.** On a set of at most $M$ weighted objects, suppose the objects passing every test in a finite list have nonzero total weight. Then at most $\log_2 M$ of the tests suffice for a nonzero total. Group by complete outcome vectors, dropping groups of weight zero. With one group use no tests. Otherwise split on a test separating two remaining groups and recurse on the smaller side by group count. If the resulting tests alone have zero total on both sides combined, the two sides have opposite nonzero totals. Add the positive requirement on the splitting test. Each recursion halves the group count. In this argument any nonzero outcome group suffices to start the recursion.

## 6. Preserving adjacent reports

Give each nonempty interval of reports weight $+1$ or $-1$ according to its stream as in Section 3. There are at most $M=2(n+1)^2$. Among intervals spelling $V$, passing all gap tests gives a nonzero total. By Section 5 choose a set $J$ of $O(\ell)$ gap tests that already gives a nonzero total there.

**Keep the endpoints.** Take a family $R$ of probes changing at the first and last slots of $V$ and at both ends of each gap in $J$, using one probe per required slot. Write $V_0=T_R(V)$. Each tested pair now has known adjacent positions in $V_0$. Let $E$ consist of intervals trimmed for $R$ with trace spelling $V_0$ and passing the chosen gap tests at those trace positions. Its members spelling $V$ have nonzero total weight.

**Protect each pair.** For each descriptor word represented in $E$ and distinct from the reference word, choose one distinguishing probe $\psi$ from Section 5. For this probe impose a test on the descriptor word $Z'$ of an interval,

```math
T_{R\cup\{\psi\}}(Z')=T_{R\cup\{\psi\}}(V).\tag{5}
```

The two joint traces must agree in their full descriptor sequences. The timestamps themselves need not coincide. In particular the probe has the same final state. Passing all such tests within $E$ is therefore equivalent to spelling $V$. Apply the sparse test lemma on $E$ to retain $O(\ell)$ tests with nonzero joint weight. Let $S$ contain $R$ and the newly selected probes.

For every surviving interval the two positions of each tested gap stay adjacent even in the $S$-trace. Indeed projecting either side of (5) onto $R$ identifies the same numbered positions of $V_0$. No intervening report occurs on the right, since the original slots in $V$ were adjacent. Thus that extra probe retained no report between them. This holds separately for each added probe, hence for their union.

**Fix one trace.** Partition the survivors by $S$-trace descriptors and take a word $U$ giving nonzero total. Its length $s$ is $O(\ell^2)$, since each probe has mass $O(\ell)$ by trace agreement on its own test or on $R$. Their combined descriptor alphabet has size $O(\ell^2)$. An interval belongs to this part exactly when trimmed for $S$, with trace spelling $U$ and the prescribed tests on the identified adjacent gaps of $U$. Indeed projection recovers every test (5), the $R$-trace and its retained ends. Projection is determined by $U$ alone. The reverse implication follows from the construction.

## 7. Counting overlaps with local clocks

As in [Bathie, Section 7](https://arxiv.org/pdf/2612.13417v1#page=12), ignore descriptors outside the combined probe alphabet. Trimmed intervals correspond bijectively to trimmed intervals of the remaining stream, keeping the original timestamps. The endpoint reports must be retained by the probes. Put $U=u_1\ldots u_s$. For a tested gap after slot $j$, let $\mu_j$ be its modulus and $v_j$ its required residue. At other stages including 0 and $s$ use $\mu_j=1,v_j=0$. Allocate cells $(j,a)$ for $0\le j\le s$ and $0\le a<\mu_j$. We use only

```math
\sum_{j=0}^s\mu_j\le s+1+|J|\max_i q_i=O(\ell^2)\tag{6}
```

cells. The tested pairs have distinct starting slots, so each gap needs at most one modulus. Each input bit advances each clock by one modulo its own modulus.

Let $F_j$ be the descriptors that would change some probe after the first $j$ letters of $U$. For $j<s$ we have $u_{j+1}\in F_j$ since $U$ is its own trace. For $j>0$ we also have $u_j\in F_j$. An injective update that changed a vector cannot fix its new value.

At each report in the filtered stream with descriptor $c$, the following moves are legal.

**Advance.** If $j<s$, $c=u_{j+1}$ and $a=v_j$, move to $(j+1,0)$.

**Wait.** If $0<j<s$ and $c$ is outside $F_j$, stay in the same cell.

A legal path from source $(0,0)$ to sink $(s,0)$ reads exactly one of the chosen intervals. It must advance at both ends. In between, every report changing a probe forces the prescribed advance, and the intervening clock counts all elapsed input bits. Conversely a matching interval obeys these rules.

For each $c$ the legal moves form a partial injection. The two guard properties exclude both a conflicting wait at the origin and a wait at the destination of an advance. Complete each partial injection arbitrarily to a permutation of all cells. No legal move enters the source or leaves the sink.

**Count.** Place one token per cell and mark just the source token live. Apply ticks and report permutations to all tokens. On a report a token becomes live exactly if it enters the source or was live and moves legally. Count live arrivals at the sink. After each report the live cells represent precisely the legal suffix paths, including the empty suffix at the source. Induction uses injectivity and the absence of legal entries to the source. Thus every match, including overlapping matches, contributes once.

## 8. Reading bits and choosing parameters

The total counts of Section 7 differ by a nonzero integer of magnitude at most $M$. Choose a prime $P=O(\ell)$ avoiding that difference. At least one token has unequal tallies modulo $P$, since otherwise the sums would agree. Track just this token, its live flag and its tally. This costs $O(\ell^3)$ states. The movement rule for a single token depends only on the current cell, bit ticks and reports. The other tokens are used only to prove existence.

**Binary reader.** A real descriptor is just the phase of the report modulo $p$. Only a set $D$ of $O(\ell^2)$ finish phases matters for the probes. Use the filtered prefix matcher of [Bathie, Lemma 23](https://arxiv.org/pdf/2612.13417v1#page=14). Here are the details.

After $t$ bits store the longest proper prefix of $w$ that is a suffix of the input so far and, if completed, would end at a phase in $D$. For positive length $a$ store its finish phase as well. This recovers the current phase by subtracting $2k-a$ modulo $p$. If no positive length qualifies, store only the current phase. Each shorter possible match is a suffix of the stored prefix and its phase condition is determined. A new qualifying match of length greater than one must previously have had a qualifying prefix, with the same finish phase. Thus all updates and full reports can be computed, including a new match of length one. This costs at most

```math
p+(2k-1)|D|=O(h\ell+(d+k)\ell^2)
```

states by (3). Process the special report at time zero in the initial token state if retained. At each bit tick the token's clock, then apply the report update if the reader signals one. Choose as accepting states those with the tally reached on the first input.

**Balance.** For all sufficiently large $n$ take

```math
k=\lceil n^{1/4}\ell^{-1/4}\rceil,\qquad h=\lceil n^{1/4}\ell^{3/4}\rceil.
```

Then $2k\le n$, $kh\le n$ and $d=O(n^{1/4}\ell^{-1/4})$. The reader costs $O(n^{1/4}\ell^{7/4})$ states. Its product with the tracked token gives (1). The early separators of Section 2 fit this estimate, and a larger absolute constant covers bounded $n$ by direct reading.

The asymmetric test is needed only for a power moment of the passing starts. After the clock has been chosen we need no spacing of further copies or even of all the original passing windows. The remaining operations preserve a nonzero signed difference. Selecting final states by the first input gives the required orientation regardless of which stream supplied the reference.

### Scope of formal verification

A separate Lean proof covers the overlap signs, the chain estimate and the preservation of adjacency. Its compression result assumes distinguishing probes, the stated bounds on their cost and a class of nonzero signed weight. The prime choices, moment argument, probe construction, scanner and asymptotic bound are outside that verification.
