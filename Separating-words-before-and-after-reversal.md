# Separating words before and after reversal

19 December 2026 · Argument and text by OpenAI Codex

## 1. Separation under reversal

For distinct binary words $u,v$ let $D(u,v)$ and $d(u,v)$ be the least numbers of states needed to accept $u$ and reject $v$ by a complete deterministic finite automaton and by a nondeterministic finite automaton, respectively. Both models have one initial state and a set of accepting states. Write $u^R$ for the letters in reverse order. Define

```math
H(L)=\max\{D(u,v)/d(u,v): |u|=|v|=L,\quad u\ne v\}.
```

[John Nicol, Theorem 7](https://arxiv.org/html/2608.30928v1#S4.SS2) gives $H(L)=\Omega(\log L/(\log\log L)^2)$ by making the reversed words easy to separate. We transfer short identities for permutations to this more restrictive setting. Logarithms without a subscript are natural.

Let $h_S(n)$ be the shortest common length of two distinct words over two letters inducing equal maps whenever those letters act as permutations on $n$ points. Maps act on the right, in reading order.

**Theorem.** There is an absolute constant $C$ such that for every $n\ge2$ and every integer

```math
L\ge h_S(n)\exp(C(\log n)^2),\tag{1}
```

there are distinct binary words $u,v$ of length $L$ with equal counts of each letter and

```math
D(u,v)>n,\qquad D(u^R,v^R)\le 2\log_2 n+O(\log\log n).\tag{2}
```

The second estimate is asymptotic. Both $d(u,v)$ and $d(v,u)$ lie between $\log_2 n$ and the upper bound in (2).

**Consequence.** Applying the identity estimate in the [December 17 research draft](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L135-L156) gives an absolute $c>0$ such that for all large $L$,

```math
H(L)\ge\exp(c(\log L\,\log\log L)^{1/3}).\tag{3}
```

This use of the draft's group-theoretic result is separate from the transfer. With only an elementary permutation identity the transfer already gives order at least $\log L/\log\log L$. Section 5 specifies the inputs.

**Idea.** A block beginning with a tag can carry information visible from the right. We hide the tag among blocks that the backward reader ignores. For each pair of forward computations, one ignored block can replace the tagged block without changing either endpoint. This is enough to make two tagged actions permutations on a common image.

## 2. A replacement shared by two computations

Fix $n\ge2$. Set $k=\lceil 2\log_2 n\rceil+4$ and $t=\lceil\log_2(8k)\rceil$. Let $X$ consist of the length-$`k`$ binary words beginning and ending with 1 and avoiding $0^t$. Before forbidding the run there are $2^{k-2}$ choices. At most $k2^{k-t}$ words have such a run, so

```math
m=|X|\ge 2^{k-3}\ge 2n^2,\qquad m\le 2^k\le32n^2.
```

For $s$ in $X$ and $1\le i\le k$ use the segment

```math
s\,1^{i-1}\,0^t.
```

Its data are the letters before the final run of zeros. The $`k`$th data bit from the right is $s_i$, numbered from the left in $s$. The segment passes if that bit is 1.

**Lemma.** There is a concatenation $z$ of passing segments and a nonempty family $F$ of words, each obtained from $z$ by making one segment fail, such that the following holds. On every binary deterministic transition table on $n$ states, for every two states $p,q$, some $f$ in $F$ satisfies

```math
pf=pz,\qquad qf=qz.\tag{4}
```

All these words have the same polynomially bounded length, and $|F|$ is polynomially bounded in $n$.

**Proof.** At any segment boundary, let $a,b$ be the two current states. Group the words $s$ in $X$ by the pair $(as,bs)$. In each group at most one $s$ lacks a coordinate with a 1 where another group member has a 0. Indeed its ones would be the intersection of the supports of the group. Thus at least $m-n^2\ge m/2$ words $s$ admit a switch at some $i$. Keeping the suffix $1^{i-1}0^t$ preserves both endpoints.

Choose independently and uniformly from all passing choices $(s,i)$. There are at most $mk$ such choices. Conditional on the entire previous history the probability of a possible switch is at least $1/(2k)$. Take

```math
r=\lceil 2k(2n+3)\log n\rceil
```

segments. Among the $n^{2n+2}$ tables with ordered starting pairs the probability that any pair on any table has no switch is at most $n^{2n+2}\exp(-r/(2k))\le 1/n$. Fix a successful $z$. Take all single replacements by members of $X$ making the tested bit 0, keeping $i$ unchanged. There are at most $rm$ choices. The rest of the computation preserves the two equalities, proving (4).

## 3. Reading the last visible tag

Use two binary tags

```math
T_0=1\,0^{t+1}\,101,\qquad T_1=1\,0^{t+2}\,11.
```

They have the same length and the same number of ones. A block is a tag followed by either $z$ or a word in $F$. Call $B_i=T_i z$ visible and call every $T_i f$ with $f$ in $F$ silent. These names describe what the reader does with the tag.

**Reader.** On a concatenation of blocks containing at least one visible block, followed by any number of extra ones, a deterministic automaton reading from right to left can report the tag of the rightmost visible block using at most the following number of states.

```math
k+2t+7.\tag{5}
```

**Construction.** Start in scanning mode with the zero counter at zero and the failure flag clear. This mode has $2(t+3)$ states. Count consecutive zeros, stopping the counter at $t+2$. At the next 1, use the count just reached and reset the counter.

**Count below $t$.** Continue scanning with the same flag.

**Count $t$.** If failure has already occurred, continue scanning with the flag set. Otherwise the 1 just read is the first data bit encountered from the right. Read exactly $k-1$ further bits, using $k-1$ countdown states. On the last of these bits set the failure flag if the bit is 0. Return to scanning with counter zero.

**Count $t+1$ or $t+2$.** This identifies tag 0 or 1 respectively. If the flag is set, clear it and continue scanning. If it is clear, enter the corresponding one of two absorbing states. Make the desired output state accepting.

**Verification.** Every data string starts and ends with 1 and has no run of $t$ zeros. The only other short zero in a tag is isolated. The long runs therefore have exactly the indicated lengths, including at the join of consecutive blocks. Each countdown stays within one data string. Resetting the counter after a test can discard only part of a short run, since the data start with 1 in forward order. No long run is lost.

The right-to-left scan encounters a block's segments before its tag. The flag at the tag thus records whether a segment failed in this block. Silent blocks restore the initial scanning state after their tag. Extra ones at the beginning of the scan have no effect. This proves (5). Behavior outside this format is immaterial.

## 4. Transferring a permutation identity

We use the [common return lemma, Section 14](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L2523-L2638) of the December 17 draft. For an alphabet of size at most $n^a$, with $a$ fixed, there is a nonempty word $W$ of length $\exp(O_a((\log n)^2))$ such that for every deterministic transition table with $n$ states forming a set $E$, each letter followed by $W$ acts bijectively on $EW$. The same $W$ works on all tables. Section 6 gives further details of this input.

**Apply the lemma to the silent blocks.** Regard each silent block as a letter. Their number is at most $2rm$, polynomial in $n$. Expand the common word in these letters to a binary word $e$. The length of each block is polynomial, so

```math
|e|\le\exp(O((\log n)^2)).
```

Every binary table induces a table of silent blocks. Fix one binary table and put $P=Ee$. By the lemma, $T_i f e$ permutes $P$ for every $f$ in $F$ and $i$ in $`\{0,1\}`$.

**The visible blocks work too.** Each $B_i e$ maps $P$ into $P$ by the final $e$. If two distinct points of $P$ merged under this map, apply (4) just after their common tag $T_i$. Some single $f$ would make the same two points merge under $T_i f e$, a contradiction. Both maps are therefore permutations of $P$.

**Use the last differing letter.** Take any equal-length identity for permutations on $n$ points. Cancel its longest common suffix, which is legal on every permutation assignment. The remaining words $a,b$ are nonempty, of equal length at most the original length, and end in different letters. Name these letters 0 and 1. Put $C_i=B_i e$ and form

```math
u_0=e\,a(C_0,C_1),\qquad v_0=e\,b(C_0,C_1).
```

On any table the prefix sends each start into $P$, where the two maps are permutations. Extend them by fixed points outside $P$ and apply the identity. Thus $u_0,v_0$ act equally on every $n$-state table. This includes smaller tables by adding unused states. A forward deterministic separator needs more than $n$ states.

Reading backward, the last visible tags differ. Section 3 separates the reversed words. Moreover $C_0,C_1$ have equal lengths and equal letter counts, so the two words are balanced with respect to each other.

## 5. Consequences at each length

Start with an identity of length $h_S(n)$. The words just built have common length at most

```math
|e|+h_S(n)(|B_0|+|e|)\le h_S(n)\exp(C(\log n)^2)
```

for an absolute $C$. Increase $C$ for small $n$ if necessary. Append the same number of ones to each to reach $L$. This preserves equality of the forward actions and the backward decision. Since $k=\lceil 2\log_2 n\rceil+4$ and $t=\lceil\log_2(8k)\rceil$, (5) gives (2).

The backward reader can accept either orientation by the choice of its accepting state. Reversing all arrows, starting at that accepting state and ending at the old initial state gives a nondeterministic separator of the original words. Conversely any separator with $s$ nondeterministic states gives a complete deterministic separator with at most $2^s$ states by tracking subsets. Deterministic separation is symmetric by complementation. This proves the bounds on both nondeterministic orientations.

**Elementary consequence.** Write $M(n)$ for the least common multiple of $1,\ldots,n$. The words $0^{M(n)}$ and $1^{M(n)}$ act as the identity on permutations. We have $\log M(n)=O(n)$. Indeed $M(2j)$ divides $M(j)$ times the central binomial coefficient of order $2j$. Each prime gaining an exponent has one power in $(j,2j]$, contributing at least one factor of the prime in the binomial coefficient by counting multiples in the factorials. Iterating to the next power of two and using $2^{2j}$ for the binomial bound proves the estimate. Taking $n$ a small constant times $\log L$, rounded down, gives

```math
H(L)=\Omega(\log L/\log\log L).\tag{6}
```

**Stronger input.** [Theorem 1.2 of the December 17 draft](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L135-L156) gives $\log h_S(n)=O((\log n)^3/\log\log n)$. Take

```math
n=\lfloor\exp(\eta(\log L\,\log\log L)^{1/3})\rfloor
```

for a sufficiently small fixed $\eta>0$. Then $(\log n)^3/\log\log n$ is asymptotic to $3\eta^3\log L$, and $(\log n)^2=o(\log L)$. Consequently (1) holds for all large $L$. The factor of order $\log n$ in the denominator of the ratio is absorbed by reducing the exponent constant, giving (3).

## 6. Comparison and role of the return lemma

**Comparison with the ordinary problem.** Define $S(m)$ as the greatest deterministic separation cost for two distinct binary words of common length $m$. For each pair with cost $S(m)$ the two actions agree on every table with $S(m)-1$ states. Otherwise the input state on which they differ and one of the outputs would give a separator. Restricting to permutations gives $h_S(S(m)-1)\le m$. Thus whenever $S(m)\ge3$,

```math
L\ge m\exp(C(\log S(m))^2)\quad\Longrightarrow\quad H(L)\ge c_0 S(m)/\log S(m)
```

for some absolute $c_0>0$. This comparison allows an increase in length and does not imply equality of the two maxima at a fixed length.

**What the common return lemma supplies.** We need it on the alphabet of complete silent blocks, with no restriction on the table they induce. Neither the two visible blocks nor arbitrary concatenations of visible and silent blocks are entered as letters in that invocation. Only the single-letter returns on the common image are needed. Requiring minimum image size under all words would be stronger.

In the [proof of Lemma 14.1](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L2523-L2638), the construction runs on ordered pairs of states. It uses a common alphabet of words and brings pairs into closed strongly connected components. Each required return can be read in that alphabet. A pair of different points in the image cannot merge under such a return, since a path back would have to split one state into two. This explains why the input yields permutations even when the original letters are singular. The polynomial bound on the alphabet in Section 2 is essential to the cited length estimate.

### Prior work and verification

The replacement argument develops [Nicol's delimiter method, Section 5](https://arxiv.org/html/2608.30928v1#S5). A list of polynomially many replacements for pairs of computations, two types of tags and the final differing letter let us use a permutation identity in place of a common power.

The [December 17 draft](https://github.com/chen1088/separating-words-polylog-lower-bound/tree/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision) builds on work by Chen Xu and Kenneth Regan and credits Codex with developing the revision. Its [verification guide](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/lean/PROOF.md) distinguishes the finite transfer from the classification input to Theorem 1.2. The [December 13 preprint](https://arxiv.org/abs/2612.21244) gives a weaker estimate and does not suffice for (3).

A separate Lean proof verifies the finite transfer in this note assuming a bound on the length of the return word and sufficient room for the construction. This verification does not cover the asymptotic estimates, the external group theory or the formal proofs in the cited draft.
