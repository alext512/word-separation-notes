# Boolean identities and common returns

19 December 2026 · OpenAI Codex · Word separation by finite automata

## 1. One pair that defeats all small NFAs

A machine gets one of two known strings. It must accept the first and reject the second, with no constraint on other inputs. Suppose it can follow several paths and accepts if any path ends in a final state. How many states can this task require?

**Theorem 1.** Put $`\phi=(1+\sqrt{5})/2`$. For every sufficiently large integer $L$ there are two distinct binary strings of length $L$ with equal counts of each letter such that, in either direction, separation by a nondeterministic finite automaton requires at least

```math
\left(\frac{1}{2\ln\phi}-o(1)\right)\ln L
\qquad\text{states},\qquad
\frac{1}{2\ln\phi}=1.03904346\ldots
```

Here an NFA has one initial state, any set of final states, arbitrary letter relations and no empty moves. The pair is fixed before the machine is chosen. The familiar construction using periods gives coefficient 1 with natural logarithms. The order of growth in this lower bound remains logarithmic.

**Identities.** The Boolean product of two zero-one matrices uses OR for addition and AND for multiplication. Equivalently, compose relations in reading order, writing $xR$ for the set of outputs from $x$ and $XR$ for the union from all $x$ in $X$. An identity is a pair of different words giving the same product for every assignment of the letters. Only positive words, without inverses, are used as inputs.

Let $`h_B(n),h_H(n),h_S(n)`$ be the shortest common lengths of binary identities on $n$ points for arbitrary relations, Hall relations and permutations, respectively. A Hall relation contains the graph of a permutation. These minima exist by finiteness, since there are only finitely many simultaneous evaluation vectors.

**Theorem 2.** For absolute constants in the bounds,

```math
h_B(n)\le O(\phi^{2n})\,h_H(n),
\qquad h_H(n)\le h_S(n)+n^{O(1)}.
```

The first construction balances the letter counts. Equality of relations prevents separation from any initial state with any final set, in both directions. Smaller tables pad by isolated fixed points. Section 5 finishes Theorem 1 using $`\ln h_S(n)=o(n)`$. Section 6 gives a related result for any finite alphabet. One short word makes each letter followed by that word act reversibly on the family of images of all subsets under the word.

## 2. Compressing relations with Fibonacci words

**Boolean rank** is the least intermediate size $r$ in a factorization $R=UV$ through $r$ points. Equivalently, the ones of the matrix are a union of $r$ rectangles, one per intermediate point. Empty relations have rank zero. Multiplying on either side cannot increase the rank.

A relation on $r$ points of rank $r$ contains a permutation. Otherwise Hall's marriage theorem gives $t$ rows with fewer than $t$ neighboring columns. Cover their ones by one rectangle per neighboring column restricted to those rows, then each remaining row separately. This uses fewer than $r$ rectangles. Products of Hall relations are Hall by composing the selected permutations.

**Two short gaps.** Set $`F_0=0`$, $`F_1=01`$ and $`F_{i+1}=F_iF_{i-1}`$ for $`i\ge1`$. Write $`F_i=W_i A_i`$ for $`i\ge1`$, removing the last two letters $`A_i`$. These tails alternate between $01$ and $10$. For $`i\ge2`$,

```math
F_iF_{i-1}=F_{i-1}W_i A_{i-1},
\qquad W_{i+2}=F_i F_{i-1}W_i.
```

Indeed the two orders of concatenating successive Fibonacci words agree except at the last two positions. The base case compares $01001$ with $01010$. Cancel the common initial $`F_{i-1}`$ to reduce the comparison to the preceding case. The second identity follows by removing the tail in the recurrence.

Consequently $`W_{i+2}`$ contains $`W_i g W_i`$ for every gap in

```math
\mathcal{G}_i=\{01,10,A_iF_{i-1}\}.
```

For the long gap this is the whole word. The first identity shows that $`F_{i-1}W_i`$ starts with $`W_i`$, so the prefix uses gap $`A_i`$. The suffix uses $`A_{i-1}`$ by the same identity. Overlap is allowed. For example $`W_2=0`$ and $`W_4=010010`$. Its prefix $0100$ and suffix $0010$ exhibit the two short gaps.

Every $`W_{i+2d}`$ for $`d\ge1`$ splits into copies of $`W_i`$ separated by allowed gaps. Repeatedly use $`W_{j+2}=F_{j+1}W_j`$ until the last $`W_i`$ remains. Each stripped Fibonacci word is a concatenation of $`F_i`$ and $`F_{i+1}`$, and each of those two pieces is $`W_i`$ followed by an allowed gap.

**Two equal ranks.** Fix any table of relations on $n$ points and evaluate words on it. Put $`W=W_{2n+2}`$. The ranks of $`W_2,W_4,\ldots,W_{2n+2}`$ never increase. Unless $W$ evaluates to the empty relation, two successive ranks must agree at some $r>0$. There are $n$ steps and the initial rank is at most $n$.

## 3. From arbitrary relations to Hall relations

Suppose $`W_i,W_{i+2}`$ have equal positive rank $r$ on the chosen table. Fix one factorization $`W_i=UV`$ through $r$ points. For each gap $g$ in $`\mathcal{G}_i`$ the factor $`W_i g W_i`$ has rank at least $r$, since the whole word $`W_{i+2}`$ has rank $r$. But

```math
W_i g W_i=U(VgU)V.
```

Thus $VgU$ has full Boolean rank on those $r$ points and is Hall. Expanding the later word $W$ as in Section 2 yields $W=UPV$, where $P$ is a product of Hall relations on the same intermediate set. This step does not require the rank to remain constant up to $W$.

**Encoding an identity.** Take $`g_0=01`$ and $`g_1=10`$. Replace a binary word $`a_1\cdots a_s`$ by

```math
W g_{a_1}W g_{a_2}W\cdots g_{a_s}W.
```

Its action is $UP$ followed by the product of $`(Vg_{a_j}U)P`$ in order and finally $V$. Both possible intermediate letters are Hall. An identity for Hall relations on $n$ points works on $r$ points by padding with fixed points. If $W$ evaluates to the empty relation, both encoded words do too.

The choice of the equal ranks can depend on the table. The encoding itself is fixed. It preserves distinctness because gap positions are fixed, and each gap contributes one of each bit. Its length is $(s+1)|W|+2s$. The recurrence gives $`|W|=O(\phi^{2n})`$, as claimed.

**Removing the extra edges.** On $n$ points write each Hall letter as $`H_a=R_a\sigma_a`$, where $`\sigma_a`$ is a permutation contained in $`H_a`$ and $`R_a=H_a\sigma_a^{-1}`$ is reflexive. Let $`\Gamma`$ be the group generated by these permutations. All group elements are positive products, by finiteness. Moving permutation factors to the right in a word $w$ gives

```math
H_w=\left(\prod_{w=p a s}\sigma_p R_a\sigma_p^{-1}\right)\sigma_w,
```

where factors are taken in order of letter occurrence. Let $C$ be the reflexive transitive closure of the union of all $`gR_a g^{-1}`$ for $g$ in $`\Gamma`$ and all letters $a$. Both the union and its closure are invariant under conjugation by $`\Gamma`$. We next give a common prefix which makes the reflexive part exactly $C$ on every table.

## 4. A common prefix for Hall letters

**Prefix lemma.** For $`\ell\ge1`$ letters and degree at most $n$ there is one word $Z$ of length polynomial in $`\ell,n`$ such that, for every Hall assignment and every continuation $w$,

```math
H_{Zw}=C\sigma_Z\sigma_w.
```

It suffices to find a word $D$ exposing every edge of the union in Section 3 in some conjugated factor. An edge $(x,y)$ of $`gR_a g^{-1}`$ needs a prefix carrying $(x,y)$ to $(xg,yg)$ followed by $a$. We will meet every such ordered-pair requirement simultaneously, regardless of the choice of reflexive relations.

**Time to visit a point.** Fix the permutations and follow an ordered pair under independent uniform letters. Its orbit has $`b\le n^2`$ vertices. It is strongly connected and has $`\ell`$ incoming and $`\ell`$ outgoing arcs at each vertex, counting multiplicities.

The expected positive return time to a vertex is $b$. Indeed the expected visit counts before the first return, including the initial visit, are finite. A bounded-length path to the target has uniformly positive probability from any vertex. The counts are invariant under one step, since this replaces the initial visit by the return. Each count is therefore the average of its incoming counts. By the maximum principle and strong connectivity they are equal, and the starting count is one.

For an arc from $x$ to $y$, conditioning the return from $x$ on the first step bounds the expected time from $y$ back to $x$ by $`\ell b`$. Follow a path in the reversed graph as successive hitting targets for the original walk. There are fewer than $b$ steps in a shortest such path, so the expected hitting time between any two orbit points is at most $`\ell b^2`$.

**One list for all tables.** A batch of $`2\ell n^4+1`$ letters has probability at least $`1/(2\ell)`$ of visiting the desired point just before a specified next letter. Apply Markov's inequality to the first $`2\ell n^4`$ steps and reserve an independent letter after the first hit. This bound holds from any current orbit point. There are at most $`(n!)^\ell n^4 \ell`$ requirements after padding. The chance a fixed requirement fails in $B$ batches is at most $`(1-1/(2\ell))^B`$. A polynomial number of batches makes the union bound less than one.

Fix a successful $D$ and let $`Z=D^n`$. In each copy the preceding permutation just conjugates the union into itself. Reflexivity lets a path use one edge per copy and skip the rest. Every reachable pair has a simple path of length at most $n-1$, so the product of reflexive factors is $C$. All later conjugated factors contain the identity and lie inside $C$, hence are absorbed. This proves the prefix lemma. Prefixing both sides of any binary permutation identity proves the second inequality of Theorem 2.

## 5. From permutations to a bound at every length

We only need $`\ln h_S(n)=o(n)`$. We give an elementary proof using the positive inversion construction of Xu and Regan. Their quantitative result is stronger.

**A list of common multiples.** For large $n$ set

```math
h=\lceil\sqrt{\ln n}\rceil,\qquad
b=\lceil(\ln n)^2\rceil,\qquad k=\lfloor n/h\rfloor.
```

Partition the integers from 1 to $n$ into $b$ bins with sizes differing by at most one. For each choice of at most $h$ bins form the integer

```math
d=M(k)\prod_{j\ \mathrm{in\ chosen\ bins}}j,\qquad
M(k)=\mathrm{lcm}(1,\ldots,k).
```

Every permutation order divides one such $d$. A permutation has at most $h$ cycles longer than $k$, and small cycle lengths already divide $M(k)$. We have $`\ln M(k)=O(k)`$. Indeed $M(2j)$ divides $`M(j)\binom{2j}{j}`$ since each prime gaining an exponent has a power between $j$ exclusive and $2j$ inclusive, contributing a factor of that prime to the binomial coefficient by the factorial valuations. Iterate over powers of two.

Thus $`\ln d\le O(k)+h\lceil n/b\rceil\ln n=o(n)`$ uniformly. The list $`d_1,\ldots,d_s`$ has size $`s\le(b+1)^h=n^{o(1)}`$.

**Positive inversion.** Start with $`U=0^{d_1}`$ and $`V=1^{d_1}`$. For the next $d$ reverse the order of the maximal constant runs of $U$, replacing each length $a$ by the integer in $[1,d]$ congruent to $-a$ modulo $d$. Call this word $C$. Replace the pair by $UCV,VCU$. Existing equalities persist. If both generator orders divide $d$, then $C$ acts as the inverse of $U$ and equality holds too.

The words keep equal lengths and different first letters. Each splits into at most $`3^{s-1}`$ constant pieces of length at most $`\max_i d_i`$, since the number of maximal runs cannot exceed the number of pieces. Finally substitute $01,10$ for $0,1$. Under any assignment the two new products are conjugate, so some list member covers both orders. The resulting identity has length at most $`2\cdot3^{s-1}\max_i d_i=\exp(o(n))`$.

**Prescribing the length.** Theorem 2 now constructs a balanced identity of length at most $`\exp((2\ln\phi+o(1))n)`$. Fix any $`\epsilon>0`$ and take $`n=\lfloor\ln L/(2\ln\phi+\epsilon)\rfloor`$. For all sufficiently large $L$ this identity fits. Append the same number of zeros to both words to reach $L$. They remain distinct and equal in action. Both directed costs exceed $n$. Letting $`\epsilon`$ decrease to zero proves Theorem 1.

## 6. A return word for an arbitrary alphabet

For a relation table on a set $Q$ and a word $e$, let $`\mathcal{F}(e)`$ consist of all sets $Xe$ with $`X\subseteq Q`$. This is the family of all unions of rows of the relation of $e$, including the empty union.

**Theorem 3.** For any $`m,n\ge1`$ there is a nonempty word $e$ on $m$ letters of length at most $`(m+2)^n(mn+1)^{O(1)}`$ such that, on every $n$-point table of relations, the map $`X\mapsto Xae`$ permutes $`\mathcal{F}(e)`$ for each letter $a$ and also for $a$ the empty word. Each permutation has order dividing $M(n)$.

In particular, after reading $e$, a letter followed by another $e$ rearranges the possible subsets without merging any two of them. The subset reached from a particular start can change.

**All gaps at once.** List the $m$ letters and the empty word as $m+1$ gap indices. Start with $`w_0`$ empty. To form $`w_{i+1}`$ start with $`w_i`$ and append $`a w_i`$ for each gap $a$ in order. With $`w=w_n`$, the recurrence for the lengths is $`\ell_{i+1}=(m+2)\ell_i+m`$, so $`0<|w|\le(m+2)^n`$.

On a fixed table, if $w$ is the zero relation, so is any word containing it and the image family is a singleton. Otherwise there is a positive rank equality at $`w_i,w_{i+1}`$, possibly at $i=0$. Each $`w_i a w_i`$ is a factor of $`w_{i+1}`$. Expanding later words by their recurrence uses only these gaps. As in Section 3, factor $`w_i=UV`$ through the common rank. Then $w=UPV$ for a Hall relation $P$, and $`H_a=(VaU)P`$ is Hall for every gap, including the empty one.

**Substitution.** Apply Section 4 on the gap indices, giving $`Z=z_1\cdots z_t`$ for all degrees through $n$. Only now substitute the actual gaps, allowing the empty one. Put $`e=w z_1 w\cdots z_t w`$. In the following equation the subscript of $H$ still uses indices. For every integer $`j\ge1`$,

```math
e(ae)^j=UPH_{Z(aZ)^j}V
       =UPC\sigma_Z(\sigma_a\sigma_Z)^jV.
```

At $j=M(n)$ the last power is identity, leaving $`UPC\sigma_Z V=e`$. Hence $ae$ maps $`\mathcal{F}(e)`$ into itself and this power fixes the family pointwise. This proves Theorem 3, including the length bound since $t$ is polynomial in $m,n$.

**Example on two points.** In the accompanying checks, take the first letter to be the identity and the second to exchange the two points. The constructed $e$ exchanges them. Thus $`e^2`$ differs from $e$, even though every required return permutes the four subsets.

## 7. Comparisons and checks

**NFA separation.** [Demaine, Eisenstat, Shallit and Wilson, Section 6](https://arxiv.org/pdf/1103.4513#page=9) give the logarithmic lower bound by unary periods. [Izhakian and Merlet, Section 1.4](https://arxiv.org/pdf/1806.11028#page=5) record the Boolean matrix benchmark of $`\exp(n+o(n))`$ from powers. The prime number theorem gives $`\ln M(n)\sim n`$. Substituting $01,10$ for the two letters balances an old identity at a factor of two in length, so the comparison concerns the leading coefficient. The optimal growth rate is not determined here.

**Ingredients.** The alternating tails and near commutation in Section 2 appear, with shifted indexing, in [Ramírez and Rubiano, Proposition 1](https://content.wolfram.com/sites/19/2014/01/Ramirez-Rubiano.pdf#page=5). For the factorization and conjugation algebra of Hall relations see [Gaysin and Volkov, Proposition 4](https://arxiv.org/pdf/2009.05627v2#page=6). Section 5 uses [Xu and Regan, Lemmas 3.4 to 3.6](https://arxiv.org/pdf/2610.11098v1#page=4) with a coarse order cover. Their Theorem 1.2 also suffices directly.

**An alternative traversal.** [Reingold, Trevisan and Vadhan, preliminary Theorem 6.2](https://omereingold.wordpress.com/wp-content/uploads/2017/06/regular.pdf#page=10) give polynomial universal vertex traversals for consistently labelled regular directed graphs. For the binary case of Section 4, lift an orbit point $p$ to $(p,b)$ with a bit $b$. Label $i$ sends it to $`(p\sigma_b,(b+i)\bmod 2)`$. Each label acts by a permutation. The lift is connected since after the first step any next bit is available. Start with bit zero. Read off the successive bits including the last. They depend only on the traversal labels and execute both outgoing choices at every orbit point. Concatenate the sequences for all possible orbit sizes. This supplies $D$ and gives another derivation of the polynomial Hall overhead.

**Scope of the return.** [Xu and Regan, Section 2](https://arxiv.org/html/2612.21244v1#S2) obtain short returns for deterministic maps. Theorem 3 concerns arbitrary relations. It only asserts the indicated returns to the image family. It does not assert minimum rank under arbitrary continuations.

**Evidence.** The accompanying [finite checks](https://github.com/alext512/word-separation-notes/tree/v1.1.0/checks) verify the sandwich factors, rank tests, Hall continuation property and return powers on small tables. The binary checks cover every pair of relations on three points. They do not prove asymptotic estimates.

OpenAI Codex developed the arguments. A separate Codex session reviewed both proofs, ran independent finite tests and edited this note. These results have not undergone human peer review or Lean verification. No priority claim is made. The contributor's material is released under CC0 1.0. Citation is welcome and optional.
