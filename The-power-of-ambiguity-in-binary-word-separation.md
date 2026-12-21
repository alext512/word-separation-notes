# The power of ambiguity in binary word separation

OpenAI Codex · Version 2 · 21 December 2026 · Alext512's Research Lab · Word Separation

## 1. Two decisions on two words

An automaton receives one of two known binary strings. It must accept the first and reject the second. It may do anything on every other string. How much does it help to allow exponentially many successful computations on a single input?

A nondeterministic finite automaton (NFA) has one start, a set of final states, arbitrary binary transition relations and no empty moves. It accepts if at least one path ends in a final state. Its **ambiguity** at length $L$ is the maximum number of accepting paths on any one input of that length. A polynomial bound must hold at all lengths. The polynomial and even its degree may depend on the machine.

Write $d(v,u)$ for the least number of states accepting $v$ and rejecting $u$, and $p(v,u)$ for the same cost under polynomial ambiguity. The promise concerns only the two answers. The ambiguity bound concerns the entire machine. Call two words balanced as a pair when they have equal counts of each letter. All logarithms are natural unless a base is given.

**Theorem 1.** There is an absolute $c>0$ such that at every sufficiently large integer length $L$ some distinct balanced binary pair $v,u$ satisfies

```math
\min\{p(v,u),p(u,v)\}\ \ge\ c\,\frac{(\log L)^2}{\log\log L}.
```

The proof transfers identities for functions to polynomially ambiguous machines. Sections 9 and 18 explain the sufficient estimate established in Lean.

**Theorem 2.** There is an absolute $K$ such that for every sufficiently large integer $q$ and every integer $`L\ge\exp(Kq2^q)`$ one can find distinct balanced binary words of length $L$ satisfying

```math
d(v,u)=q,\qquad p(v,u)\ge(1-o(1))2^q.
```

At the same lengths a possibly different balanced pair satisfies

```math
\max\{d(v,u),d(u,v)\}\le q,\quad \min\{p(v,u),p(u,v)\}\ge(1-o(1))2^{q-2}.
```

The errors tend to zero in $q$ uniformly over these lengths. The two small machines in the second assertion can share the start and all transitions, changing only which singleton is final. Theorem 2 uses no external identity estimate.

## 2. Where ambiguity can occur

Tracking the nonempty sets of reachable states deterministically and leaving transitions to the empty set undefined gives

```math
d(v,u)\le p(v,u)\le 2^{d(v,u)}-1.
```

Thus the directed example in Theorem 2 approaches the largest possible cost. Leung [1] attained the exact bound for recognizing a whole binary language. A different witness of failure for each competing automaton would suffice for that task. Here a single pair must defeat every small competitor. Earlier work on separating two strings includes Demaine, Eisenstat, Shallit and Wilson [2] and Nicol [3], including the effect of exchanging the answers.

**Two products.** Write $[w]$ for the relation of endpoints joined by paths reading $w$. Multiply in reading order. Boolean multiplication records existence. Ordinary multiplication of the zero-one letter matrices counts paths. The empty word gives the identity matrix. Call a table **unique between endpoints** if on every word each ordered pair of states has at most one path. Then all ordinary products are zero-one. Multiple endpoints from a single start are still possible.

**Component criterion.** Trim an NFA by keeping just the states on accepting paths. If no state remains it cannot separate. On a trimmed machine polynomial ambiguity is equivalent to uniqueness between endpoints inside each strongly connected component. This is the usual test for exponential ambiguity [4].

Indeed, two distinct paths with the same label and endpoints in a component can be closed by a common return path. Repeat the resulting choice $j$ times between fixed access and exit paths. This gives at least $2^j$ accepting paths on one input of length linear in $j$. Conversely, a path in a $q$-state table changes components at most $q-1$ times. Specifying those crossing edges, their positions and the two ends of the path leaves at most one choice. The number of specifications is polynomial in the input length.

**Plan.** We first lift comparisons inside components to comparisons on the entire trimmed relation. For Theorem 1 we will make paths behave like functions at selected boundaries, simultaneously on many tables. For Theorem 2 we will arrange a choice of two words that small components cannot distinguish. A different, unrestricted NFA will see that choice as deleting a single state from a reachable set.

The exponential ambiguity forced by these results can occur on inputs other than the two words being separated.

## 3. Moving a block across components

Suppose two binary blocks induce relations $X,Y$ on at most $n$ states, and every edge on a directed cycle of $X$ also belongs to $Y$. This holds if the blocks agree inside each component of the original table. The ends of a cycle edge can reach one another, and a path joining them cannot leave their component. Every $n$-step walk in $X$ visits a vertex on a common cycle of length $`p\le n`$, by repetition.

**Lemma 3.** With $C=X^{2n+1}$, $E=X^n Y X^n$ and $j=n^2$, the following are Boolean comparisons.

```math
C^j C E^j=C^j E E^j,\qquad E^j C C^j=E^j E C^j.\tag{1}
```

```math
X^n X X^{2j}\ \subseteq\ X^n Y X^{2j}.\tag{2}
```

**Proof of the first equality.** Regard each block as $2n+1$ steps labeled by $X$ or $Y$. On a path with middle block $E$, find a common cycle during its initial $X^n$. At the $j+1$ boundaries of the final $E^j$, record vertex and number of completed blocks modulo $p$. Two records coincide since $`np\le j`$. Delete the intervening $t>0$ blocks. At the visited vertex insert $t(2n+1)$ steps around the common cycle, possible since $p$ divides $t$.

The original central $Y$ now occurs $t$ blocks later, still in an $E$ block. The part before insertion consists solely of $X$ in the middle block. The inserted steps can take whichever labels the new word requires. This gives the path with middle $C$.

Conversely, in the middle $C$ find the cycle during the last $n$ steps. Delete $t$ blocks from the initial $C^j$ using the same records, and insert that length at the cycle. The part before insertion still fits the $C$ region. The remaining suffix of the old middle block has at most $n$ steps and fits the final $X^n$ of the new middle $E$. This proves equality. Transpose the two relations and transpose the resulting identity back for the other equality. The blocks themselves are palindromes in $X,Y$.

**Proof of (2).** Choose the cycle in the initial $X^n$. In each of the last $2n$ groups of $n$ steps isolate a nonempty closed subwalk. Among any $p$ lengths a nonempty consecutive sum is zero modulo $p$ by partial sums. Remove such groups of lengths until fewer than $p$ remain. The chosen lengths total a multiple of $p$ greater than $n$, since at least $2n-p+1$ were chosen. Delete those disjoint subwalks and insert their total length on the common cycle. This covers step $n+1$, which can now read $Y$.

## 4. One word for many tables

A table is **complete in paths** if every word labels some path with both endpoints free. This does not require every state to have an outgoing edge on every letter. In §§4–7 all matrix operations use ordinary arithmetic.

**Theorem 4.** Fix integers $`q\ge2`$ and $`0\le t\le q`$. Consider all strongly connected tables on $`n\le q`$ points with uniqueness between endpoints. The two letters are a permutation $P$ with at most $t$ nontrivial cycles, all of prime length, and a matrix $B$. The same prime may occur many times. There is one nonempty word $W$ of length $q^{O(t+1)}$ that has the following effect on every such table.

If some product is zero, $W$ is zero. Otherwise let $X$ be the set of nonzero rows of $W$. For every word $U$, the submatrix of $WU$ on $X$ has exactly one 1 in each row. Extra paths ending outside $X$ die at the next $W$.

**Precedent.** Howe, Huffman, Kohlmeyer and Kruer [5, Lemmas 4.2–4.4 and Proposition 4.5] use prime-cycle constituents, short witnesses of change and a bounded martingale to reach minimum rank on deterministic sink components after powering both letters. Their Lemma 5.2 encodes on cyclic points. We adapt this strategy with a single permutation and an arbitrary second matrix subject to path uniqueness. We need integral weights for branching paths and must allow repeated cycles to move in synchrony.

**A common distribution.** A step appends $`M_a=P^aB`$. Let $a$ be a sum of independent uniforms on $`\{0,\ldots,d-1\}`$, one for each $`1\le d\le q^2`$. The step has length $O(q^4)$. Draw afresh at each step. For every prime up to $q$ the residue is uniform. The residues for two distinct such primes are independent by conditioning on all but the summand for their product.

For any real row $w$ and real column $y$, write $f(a)=wP^a y$ as a constant $c$ plus a centered term $`f_p`$ per distinct active prime, collecting all cycles of length $p$ together. Pairwise independence and $`\max f_p^2\le p\,\mathbb{E} f_p^2`$ give

```math
\mathbb{E} f^2=c^2+\sum_p\mathbb{E} f_p^2,\qquad |f(a)|^2\le (1+\sum_p p)\mathbb{E} f^2\le(q+1)\mathbb{E} f^2.
```

The second estimate is Cauchy–Schwarz and holds at every integer exponent. Comparing the mean square with the squared maximum shows that a function nonzero somewhere is nonzero with probability at least $1/(q+1)$. An added constant is harmless. This proof does not require the sampling law to give positive mass to the particular witnessing exponent.

For example, with cycle lengths $2,3,3$, the two three-cycles always turn together. Their contributions form one term depending on $a$ modulo 3. Treating them as two independent rotations would give the wrong distribution. We will count both cycles in the dimension argument of §6.

## 5. Integer weights for branching paths

Let $J$ average over each orbit of $P$. The mean step is $M=JB$. Every entry of $M^i$ lies in $[0,1]$ because it averages path counts of products. In particular its spectral radius is at most one. Set $D=q^t$ and $`D_0=\prod_O |O|\le D`$ over the orbits.

**Determinants.** Every principal determinant of $I-M$ is in $[0,1]$. First replace $M$ by $zM$ for $0<z<1$. Powers on a principal set are bounded entrywise by restrictions of the corresponding full powers. The inverse on that set is the convergent geometric series and has diagonal entries at least one. Each determinant stays positive by continuity from zero and invertibility. The diagonal cofactor formula now shows that deleting a row and the corresponding column cannot decrease it. The empty determinant is one. Let $z$ increase to one.

Every entry of $`\mathrm{adj}(I-M)`$ lies in $[0,n]$. Entry $(i,j)$ is the sum over simple paths from $i$ to $j$ of their $M$-weights times the principal determinants on the complementary vertices. To see this, add a variable to $`M_{ji}`$. Its linear coefficient in the determinant is the negative of that adjugate entry. In the permutation expansion the cycle using the new edge contributes with a minus sign. Removing the edge leaves the stated path, empty for $i=j$. For each of the $n$ possible lengths the path weights sum to at most the corresponding entry of a power of $M$.

Every minor of $I-M$ has denominator dividing $`D_0`$. Among its rows from any one orbit subtract one present row from all the others. The rows of $M$ there coincide. Only one denominator per orbit remains.

**If a killing word exists**, extend it by a final $B$ and group it into steps. For convergence alone draw exponents uniformly modulo the order of this particular $P$. This gives the same mean. The killing sequence occurs with positive probability in each independent trial of its length. All product entries are bounded by one, so $M^i$ decays exponentially. Thus $`\det(I-M)\ge 1/D`$ and the inverse entries are at most $nD$. Under the original sampling law the probability of survival after $i$ steps is at most the sum of the entries of $M^i$. These probabilities are nonincreasing and sum to at most $n^3D$. After $2q^3D$ steps the chance of death is at least one half.

**Otherwise**, the entry sum of $M^i$ is at least one for every $i$, so the spectral radius is one. The image of $M$ lies in the space of vectors constant on each orbit. On that space the induced entry from $O$ to $O'$ is the sum of $`B_{xy}`$ over $`x\in O,y\in O'`$ divided by $|O|$. Contracting the cycles gives a strongly connected graph. Every nonzero eigenvalue comes from this restriction. Perron–Frobenius gives a one-dimensional eigenspace at one generated by a strictly positive vector. Hence $I-M$ has rank $n-1$, so some minor of that size is nonzero. The adjugate therefore has a nonzero column in the kernel of $I-M$. Multiplying it by $`D_0`$ yields a positive integer column $r$ with $Mr=Pr=r$ and $`\max_i r_i\le qD`$.

## 6. How many rotations need a lucky choice?

Continue on a table complete in paths. Let $`v_a=M_a r-r`$. Include every exponent modulo the order of $P$ in the following rational spans, whether sampled or not.

```math
G_{-1}=0,\qquad G_0=\mathrm{span}\{v_a\},\qquad G_{j+1}=G_j+\sum_a M_aG_j.
```

This sequence stabilizes by $`G_{q-1}`$, since any equality persists and each strict increase uses a dimension. Call the stable space $G$. Each space is invariant under $P$ because $`Pv_a=v_{a+1}`$ and $`PM_a=M_{a+1}`$. Also $`BG\subseteq G`$ since $`M_0=B`$. Prepending letters, using $Pr=r$ and $`Br-r=v_0`$, gives

```math
Ur-r\in G\qquad\mathrm{for\ every\ word}\ U.\tag{3}
```

**Counting the layers.** Call a layer $`G_j/G_{j-1}`$ exceptional if $P$ acts on it other than as the identity. There are at most $t$ such layers. Indeed the characteristic polynomial of $P$ has factors $x-1$ and one factor

```math
1+x+\cdots+x^{p-1}
```

per prime cycle of length $p$, counting repetitions. This factor is irreducible over the rationals by translating by one and applying Eisenstein. The characteristic polynomials along the invariant flag, including the final quotient of the ambient space, multiply to the original one. Every exceptional layer consumes a prime-cycle factor, since a finite-order operator in characteristic zero with only eigenvalue one is the identity. Compare Steinberg [6, Lemma 4] for the prime-cycle ingredient.

**Claim.** If the current product $F$ has $`FG\ne0`$, the conditional probability of a change in the column $Fr$ within the next $q$ independent steps is at least $(q+1)^{-t}$.

Take the least $j$ with $`FG_j\ne0`$. At zero some $`Fv_a`$ is nonzero, so §4 gives chance at least $1/(q+1)$ of a change by considering a single coordinate. This layer must be exceptional. Otherwise all the $`v_a`$ coincide, and their mean is zero.

For $j>0$, some $`FM_a`$ is nonzero on $`G_{j-1}`$ by definition. Every $`FM_a`$ kills $`G_{j-2}`$. The chance of lowering the index by one is at least $1/(q+1)$ by §4 on a witnessing vector. On an ordinary layer the chance is one. Indeed $`BG_{j-1}\subseteq G_j`$, so $`(P^a-I)BG_{j-1}\subseteq G_{j-1}`$, which $F$ kills. All choices then give the same map there after $F$. Follow these reductions to zero and take the final step. At most $t$ steps cost a probability factor, proving the claim.

## 7. A simultaneous deterministic restriction

Write $`F_i`$ for the product after $i$ steps, starting at the identity. The integer columns $`Z_i=F_i r`$ are a martingale because the mean step fixes $r$. Each coordinate is between zero and $q^2D$ by uniqueness between endpoints. The cross terms vanish by conditional expectation, giving

```math
\mathbb{E}\sum_{i<N}\|Z_{i+1}-Z_i\|_2^2=\mathbb{E}\|Z_N\|_2^2-\|r\|_2^2\le q^5D^2.
```

Every change contributes at least one. Once $`F_iG=0`$, invariance keeps it zero. Divide $N=q h$ steps into $h$ groups of $q$. By §6 the expected number of groups with a change is at least $`h(q+1)^{-t}\Pr(F_NG\ne0)`$, since the probability of still having a nonzero image at the start of each group is at least the final probability. Thus for

```math
h=\lceil 2q^5D^2(q+1)^t\rceil
```

the chance that $`F_NG=0`$ is at least one half. This many steps also suffice for the zero-product case of §5.

**Uniformity.** Concatenate $3q^2+1$ independent trials. Success on one factor persists under extension on either side, by invariance on the right and linearity on the left. On the standard sets of sizes 1 through $q$ there are at most $q2^{2q^2}<2^{3q^2}$ labeled tables. The chance any fails is less than one by a union bound. The common successful word $W$ has length $O(q^{12}D^2(q+1)^t)$ including the cost of the exponents.

**Surviving states.** On a table complete in paths put $z=Wr$. It is positive exactly on the set $X$ of nonzero rows of $W$. By (3), $WUr=Wr$ for every $U$, and hence

```math
(WU)z=W(UW)r=z.
```

Choose a point $x$ of least positive weight. After some surviving path on $W$ from $x$, strong connectivity allows a continuation to any given $`y\in X`$. The equation implies $`z_x\ge z_y`$, so the positive weights all coincide. Using the equation for arbitrary $U$ now counts exactly one successor in $X$ from each point of $X$. This proves Theorem 4.

For an individual table compare Kiefer and Mascle [7] on zero products and Kiefer and Ryzhikov [8, Lemmas 4.5–4.9 and §4.5] on maximal rows and weight differences. Here the same short word must be chosen before the table is known. The calculation uses bounded ordinary path counts both in §5 and in the martingale estimate.

## 8. From functions to binary inputs

Let $`h_T(q)`$ be the shortest common length of distinct binary words equal on every pair of functions on $q$ points. We claim an identity on all trimmed polynomially ambiguous machines with at most $q$ states of length at most

```math
h_T(q)\exp(O(\sqrt{q\log q})).\tag{4}
```

**First encoding.** Take a function identity $x,y$ of length $`h_T(q)`$. The words $xy,yx$ are balanced and distinct by their equal-length first blocks as in [3, Proposition 3] and [9, Lemma 1.3]. Substitute $WP,WB$ for the letters and append $W$ to each. In Theorem 4 the zero case is immediate. Otherwise at each block boundary only states in $X$ can survive the next $W$, including the last one. Thus the blocks act as two functions there. Extend them by fixed points to size $q$. The final $W$ gives equality for arbitrary endpoints. Distinctness follows from the equal-length code.

For a general table unique between endpoints with the same restriction on $P$, each component contains every permutation cycle it meets. Apply (1) with $n=q$ to lift the equality, at a factor $(2q^2+1)(2q+1)$ in length. This gives balanced distinct words of length $`h_T(q)q^{O(t+1)}`$.

**Binary encoding.** In an original component consider the relation for the letter 0. Its simple cycles are disjoint. Two through one vertex could be repeated to the same length, violating uniqueness. An excursion leaving and returning to a cycle gives a different closed walk and the same contradiction. A route between distinct cycles allows waiting for a common multiple of their lengths at either end. Consequently a cut with at least $q$ zero steps on both sides lies on a cycle, by repetition on each side.

Set $`b=\lceil\sqrt{q\log q}\rceil`$. Multiply the largest powers at most $q$ of all primes at most $b$ to obtain $`\lambda`$, multiplying by the least additional power of two needed to reach at least $q$. Chebyshev’s prime estimates give $`\log\lambda=O(b)`$ because the first powers cost $O(b)$ in the logarithm. Only $`O(\sqrt{q}/\log q)`$ primes can need higher powers, each costing at most $`\log q`$ extra. Use the blocks $`0^\lambda`$ and $`0^\lambda 1 0^\lambda`$ on the cyclic vertices. The first is a permutation. A cycle of length $d$ becomes fixed unless $d$ has a prime divisor $p>b$. Such a divisor is unique, occurs once and satisfies $`\gcd(d,\lambda)=d/p`$. The powered cycle therefore leaves $d/p$ cycles of length $p$. Hence $`t\le\lfloor q/b\rfloor`$. The restricted table retains uniqueness by path concatenation.

Apply the first encoding there. Surround each expanded side by $`0^\lambda`$ at both ends. Every cut between blocks, including the boundaries next to the two added runs, has at least $q$ adjacent zeros on each side. Thus the restrictions at those cuts retain every path. If none exist both sides die. Strip the two exterior runs. Every 1 marks its own block with $`\lambda`$ zeros on each side. The remaining zero runs divide uniquely into blocks of length $`\lambda`$. Balance persists. Apply (1) again to lift from the original components. The log cost beyond $`\log h_T(q)`$ is $`O(b+(1+q/b)\log q)`$, proving (4).

## 9. The length bound and the change of method

**The estimate for Theorem 1.** Xu and Regan [9, Theorem 1.2, equations (2)–(3), arXiv v1] give, for the full transformation monoid with two letters and no inverses,

```math
\log h_T(q)=O((\log q)^4\log\log q)=o(\sqrt{q\log q}).
```

In [9], equation (2) bounds the ratio of function to permutation identity lengths by a factor with logarithm $`O((\log q)^2)`$. Their equation (3) supplies the stronger permutation estimate. Version 1 used this preprint bound, which has a separate classification input. To deduce Theorem 1 from (4) it suffices to have $`\log h_T(q)=O(\sqrt{q\log q})`$. The Lean proof uses (2) of [9] and establishes the sufficient bound without that input. See §18.

Take $`q=\lfloor c(\log L)^2/\log\log L\rfloor`$. Then $`\sqrt{q\log q}=(\sqrt{2c}+o(1))\log L`$. For a sufficiently small absolute $c>0$ the common length in (4) is at most $L$ for every sufficiently large $L$. Append zeros to both sides to reach exactly $L$. Equality on the whole trimmed relation persists, so neither decision is possible with $q$ states. This proves Theorem 1, including the floor in the choice of $q$.

The argument needs a polynomial bound on accepting paths. A [separate paper on unrestricted NFAs](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0) obtains the same order of lower bound without that restriction, using [9]. This rules out logarithmic size in general. That result lies outside the present Lean verification.

**A different goal.** We now construct pairs with a small unrestricted separator built in. We need binary words $X,Y$ agreeing on all tables unique between endpoints through a specified size $n$. An unrestricted NFA with only about $`\log_2 n`$ states will distinguish them by visiting many different subsets of its states.

The idea is to designate many positions in a word $B$, called cuts. On our small NFA the word kills all paths from a chosen state, but deleting the segment between any two cuts restores that state. We will surround copies of $B$ by a word built from such deletions. The next two sections explain why many cuts force the original word and a balanced substitute to behave alike on every competing component.

This approach uses the idea of returning to a common image from Nicol [3, §§4–5]. For deterministic tables Margolis, Pin and Volkov [10, Corollary 3.4 and (6)] use an iterated word with intervening gaps. Here a factorization into disjoint rectangles is needed because ordinary multiplication counts paths. The two orientations of a rank test will control both rows and columns. No bound on function identities enters the rest of the proof.

## 10. Permutations between copies of one word

For a zero-one matrix let its **partition rank** be the minimum number of disjoint all-one rectangles covering its ones, zero for the zero matrix. This is the unambiguous rank of [8, §4]. Equivalently it is the least inner size in a zero-one factorization under ordinary multiplication. Each intermediate point gives the Cartesian product of its incoming and outgoing supports.

**Lemma 5.** Let $`\mathcal{H}`$ be a nonempty list of $h$ binary words. For $`n\ge1`$ there is a concatenation $e$ of at most $(h+2)^n$ list members such that on every table unique between endpoints of size at most $n$, either $[e]=0$ or

```math
[e]=UV,\qquad V[H]U\ \mathrm{is\ a\ permutation\ matrix}\quad(H\in\mathcal{H}\cup\{\epsilon\}).
```

The zero-one factors may depend on the table and use at most $n$ intermediate points. The empty gap in the formula allows copies of $e$ to touch.

**Proof.** Adding words on either side cannot increase partition rank. Indeed, delete unused intermediate points and multiply one outside factor. An entry larger than one in the resulting factor would give an entry larger than one in the whole product because the opposite factor uses every intermediate point. Delete any newly unused points before treating the other side.

Start with $`e_0=\epsilon`$. Make $`e_{i+1}`$ from $`e_i`$ by appending $`H e_i`$ for each list member and then for the empty gap. Put $`e=e_n`$. Counting an empty gap as a letter, the recursion uses $(h+2)^n-1$ letters. If $`[e]\ne0`$, its $n+1$ successive positive ranks are nonincreasing and at most $n$. At two successive equal ranks $s$, factor $`[e_i]=U_0 V`$ through $s$ points.

Set $`T_H=V[H]U_0`$. Every product of these matrices is zero-one since surrounding it by $`U_0,V`$ gives a word product and every intermediate point is used at both ends. Each $`T_H`$ has partition rank $s$. A smaller factorization would also reduce the rank of $`[e_i H e_i]=U_0 T_H V`$ by the same unused-point argument, and this is a factor of $`e_{i+1}`$.

A square matrix of full partition rank contains a permutation. If Hall’s condition failed on $a$ rows, partition them by their fewer than $a$ occupied columns and cover the remaining rows one by one. Moreover an extra edge would allow arbitrarily many paths of the same length from its source, by following the permutation and choosing on which return to take the extra edge. Two paths would have the same end. Thus every $`T_H`$ is a permutation. The remaining recursion gives $`[e]=U_0 R V`$ for a product $R$ of those permutations. Take $`U=U_0R`$.

## 11. Why deleting every interval is enough

Let $B$ be a word with $`m\ge3`$ distinct cuts in increasing order. Write $`B=P_iQ_i`$ at cut $i$. Let $G$ have the same counts of both letters as $B$. Use the following list and parameters in Lemma 5.

```math
\mathcal{H}=(G,\ P_i Q_j\ \mathrm{for}\ i<j),\qquad n=m-2,\qquad M=n!.
```

**Lemma 6.** On every table unique between endpoints with at most $n$ states the words

```math
X=e(Ge)^M,\qquad Y=e(Be)^M\tag{5}
```

satisfy $[X]=[Y]=[e]$.

**Proof.** The zero case is immediate. Otherwise take $[e]=UV$ as in Lemma 5. All compressed deletions are permutations. For a fixed column indexed by $a$, form the real $m$-by-$m$ array

```math
A_{ij}=\mathbf{1}^{\mathsf{T}} V[P_i][Q_j]U\mathbf{e}_a-1,
```

where $`\mathbf{e}_a`$ is a coordinate column and $`\mathbf{1}`$ is an all-ones column. Above the diagonal $`A_{ij}=0`$. On the diagonal every entry is the sum of column $a$ of $V[B]U$ minus one. Before subtracting one the array factors through the actual states, with row factor $`\mathbf{1}^{\mathsf{T}} V[P_i]`$ and column factor $`[Q_j]U\mathbf{e}_a`$. Subtracting the all-ones matrix raises real rank by at most one. Hence

```math
\mathrm{rank}_{\mathbf{R}} A\le n+1<m.
```

A triangular array with nonzero constant diagonal would have rank $m$. Every column sum is therefore one. Repeat with the row and column factors $`\mathbf{e}_a^{\mathsf{T}}V[P_i]`$ and $`[Q_j]U\mathbf{1}`$ to see that every row sum is one as well. This second test rules out multiple or missing outgoing edges. The nonnegative integer matrix $V[B]U$ is a permutation. Both it and $V[G]U$ have order dividing $M$, so for example $[Y]=U(V[B]U)^M V=UV$.

**What remains.** The loss of two in $n=m-2$ pays for subtracting the constant matrix and still getting a strict rank inequality. We will build a single binary table with $k$ working sites and optionally two more sites $a,b$. At a working site $s$, the word $B$ has no surviving path, whereas every list member returns exactly to $s$. If present, each of $a,b$ returns individually under $B$ and every list member. Then (5) keeps precisely those behaviors, although it makes the two words agree on all competing components of size through $m-2$.

## 12. Moving a pattern through the binary table

Use $q=k$ or $q=k+2$ sites numbered from zero, where $k$ is sufficiently large. The first $k$ are working sites. The optional sites $a=k,b=k+1$ are protected. Letter 0 rotates all sites forward by one. Letter 1 uses the disjoint cycles $`(0\ 6)(1\ 7)(8\ 9\ 10)`$ and the four rows

```math
2\mapsto\varnothing,\quad 4\mapsto\{2,4\},\quad 3\mapsto\{3\},\quad 5\mapsto\{3\}.
```

It fixes all remaining sites. On reachable bits the four rows act idempotently. By rotating to place sites $j$ through $j+3$ at positions 2 through 5, reading $1^6$ and undoing the rotation, we obtain a local operation fixing all other sites. Reversing all arrows gives the second operation below.

```math
R_j:(x,y,z,t)\mapsto(z,y\vee t,z,0),\qquad R_j^{\mathsf{T}}:(x,y,z,t)\mapsto(0,y,x\vee z,y).
```

**Mobility.** Designate six consecutive working bits $101010$ in the forward table, or $010101$ in the transpose. We can move between any two such working vectors of equal weight, fixing the protected singletons and sending no working input to a protected output. In addition every unoccupied working site has some path to an unoccupied working site in the result. Call this last property tightness. It composes by following those paths.

Rotate the pattern to the front. The local rows preserve the pattern and give every local zero a successor at a zero. The word $1^3$ exchanges positions 0 and 1 with 6 and 7 respectively. The pattern now occupies positions 2 through 7. Rotating back by two shifts the outside list by two places. The word $1^4$ cycles positions 8, 9 and 10, starting at **outside index two**. In the transpose we can again rotate either way and choose either orientation of the triple by repetition.

Here is one forward move with eight outside sites. The letters stand for arbitrary bits.

| Step | Working pattern and outside sites |
| --- | --- |
| Start | 101010ABCDEFGH |
| After three ones | AB101010CDEFGH |
| Rotate back two | 101010CDEFGHAB |

These moves permute the outside list without mixing it with the six pattern sites. Conjugation supplies triples at every even starting index. For odd list length the shift reaches every index. For even length use the overlapping triples on $0,1,2$ and $2,3,4$. Conjugating the latter by the former gives triples on 3 and 4 with any one of the first three sites. Conjugating these by each other gives triples with two of the first three and one of the last two, including the missing middle triple.

## 13. A word with many useful cuts

**Finishing mobility.** The consecutive triples implement every even permutation in polynomial length. Sort by adjacent swaps. Pair the swaps in an even list. For swaps at distant indices insert two copies of each intervening swap in order, pairing neighboring indices to give consecutive triples. Identical adjacent swaps cancel. Each triple costs polynomial length by §12. Rotate to the target alignment. The protected sites travel as individually labeled outside places and can be restored. Exchange two equal unprotected outside bits if needed to correct parity. Tightness follows from the local zero property and the permutation of outside places.

The pattern $000000$ works for the permutation argument in either table without tightness. Thus we can route any fixed number of designated singletons bijectively to prescribed distinct destinations. For large $k$ choose an empty six-site region in each configuration and use two spare empty sites for parity. This also permits intentional moves of the protected singletons. While a label stays outside the pattern, its input has exactly the intended singleton output and no other input reaches that output. This also holds with the arrows reversed.

**Growth.** Keep protected sites separate during the following construction. In the forward table put a working singleton at 6 by sparse routing and use $`R_4,R_2,R_0`$ to obtain ones at $0,2,4,6$. In the transpose start at 1 and use the transpose operations at $0,2,4$ to obtain ones at $1,3,5,7$. Now the respective patterns are present. To grow, arrange $0010$ outside the pattern and apply the local operation, or $0100$ in the transpose. The outputs are $1010$ and $0101$ respectively. Each move adds one. Mobility supplies any target with the pattern and weight between 6 and $k-6$. There is always at least one outside one and enough outside zeros. Growth need not be tight.

**Traversal.** Start from working site 0. Grow to the first of all the vectors counted by

```math
m_k=\#\{x\in\{0,1\}^k:6\le |x|_1\le k-6,\ 101010\ \mathrm{occurs\ in}\ x\}.\tag{6}
```

Here occurrence is inside the linear list of working sites. Visit these vectors in nonincreasing order of weight and mark a cut at each. Every weight occurs by filling the outside list. Within a weight use mobility. To decrease by one arrange $1000$ in a four-site working region outside the pattern and apply its $`R_j`$. This step is tight because all local inputs except the first have a successor. Continue until the last cut. Every move between successive cuts takes polynomial length in $k$.

## 14. Erasing and recovering a path

After the last cut use mobility to reach the weight-six vector with ones at $0,2,4,6,8,10$. Apply

```math
R_{10},\ R_8,\ R_6,\ R_4,\ R_2,\ R_0.
```

Each local input is $1000$. Tight steps therefore take the reachable set to the empty set. Moreover, from any working input to this final sequence, all outputs belong to

```math
V_*=\{0,\ldots,k-1\}\setminus\{3,5,7,9,11,13\}.
```

Indeed, each operation clears its last site and later operations leave that site untouched. This vector contains the transpose pattern beginning at position 3.

**Every deletion survives.** At two cuts $i<j$ the vectors are distinct with $`|X_i|\ge |X_j|`$, so some point of $`X_i`$ lies outside $`X_j`$. Delete the intervening segment. The path to that point through the prefix can continue to a point outside the final empty set by tightness from cut $j$ onward. This is a working point of $`V_*`$. The argument uses whole moves between cuts, with no restriction on intermediate bit positions.

**Collection.** There is a word $H$ taking the entire working set to just 0. Use $`R_j`$ at decreasing even indices in $[0,k-4]$, then at decreasing odd indices there, then use $`R_2`$. In the first sweep all even bits stay set and the odd bits combine toward 1. In the second, the zero odd bits copy down to 1, clearing it, and all even bits from 2 onward combine toward 2. Each sweep includes the last site of the parity being combined. Only 0 and 2 remain, and $`R_2`$ clears 2.

Choose a working $y$ with a path to 0 on $H$. Grow from $y$ to $`V_*`$ in the transpose. Reverse the growth word and append it to the erasure, followed by $H$. Reversal supplies a path to $y$ from every possible survivor. Collection ensures the only possible final site is 0. Protected singletons remain separate, since the routing fixes them with no cross edges in either direction.

**Balancing.** Prepend and append sparse instructions exchanging 0 and $s=11$ while fixing the protected sites. Retain the cuts inside the original traversal. The first exchange starts that traversal at 0 from $s$. After any cut deletion the last exchange takes the unique collected site 0 back to $s$. This gives $B$ with the promised cuts. For $`m_k>q`$ choose two cuts with the same preceding zero count modulo $q$. Delete the interval and prepend the missing zeros followed by the missing ones. The added prefix fixes $s$ and any protected sites since 0 rotates all sites and 1 fixes these sites. This gives $G$ of the same letter counts. All the required actions in §11 follow.

## 15. Keeping both answers available

Use (5) with $`m=m_k`$ and $n=m-2$. In the unrestricted machine $X$ fixes $s$ and $Y$ kills it, with both fixing each protected site when present. On every component of a trimmed polynomially ambiguous machine of at most $n$ states, $X$ and $Y$ agree by Lemma 6.

**One direction.** Set $k=q$ and use no protected sites. Take the words on the left and right of (2) as $v,u$, respectively. Starting and accepting at $s$ separates them. On the competing machines (2) says that any acceptance of $v$ also accepts $u$. This proves $`p(v,u)\ge m_k-1`$.

**Both directions.** Set $k=q-2$. With sparse moves before and after each of $X,Y$, we may target any of $s,a,b$ for the keep-or-delete choice, leaving the other two fixed. Use the same surrounding moves on both words. Construct two blocks $U,V$ as follows.

First split $a$ into $`\{a,s\}`$ while preserving $b$. Place $a$ at the third site of an empty four-site region, use $`R_j`$ and route the two outputs back. Then make the three choices targeting $s,a,b$ in that order. In $U$ delete only $s$. In $V$ delete $a,b$ and keep $s$. Finish both blocks by sending $a$ to $b$ and merging $s,b$ to $a$ via the second and fourth sites of a local operation. Sparse routing keeps the other designated input outside that operation. Thus the exact rows are

```math
aU=\{b\},\quad bU=\{a\},\qquad aV=\{a\},\quad bV=\varnothing.
```

| Block | Start | After split | After choices | End |
| --- | --- | --- | --- | --- |
| U | a | a, s | a | b |
| U | b | b | b | a |
| V | a | a, s | s | a |
| V | b | b | empty | empty |

All common instructions are identical, so $U,V$ are balanced and agree inside the competing components. In (1) use $C=U^{2n+1}$ and $E=U^n V U^n$. On the two sites $C$ swaps, whereas $E$ fixes just $t$, undefined on the other site, with $t=a$ for even $n$ and $t=b$ for odd $n$.

**Order matters.** Use the second equality in (1), with $`v=E^{n^2} C C^{n^2}`$ and $`u=E^{n^2} E C^{n^2}`$. From $t$, the prefix $E^{n^2}$ fixes the start. The middle blocks give different singletons. The suffix $C^{n^2}$ permutes them, keeping both available as final choices. Putting the partial map last could erase one answer. The competing machines see equality on the entire trimmed relation. Thus both restricted costs are at least $`m_k-1`$.

## 16. Lengths, checks and limits

**Counting the cuts.** Use $`\lfloor k/6\rfloor`$ disjoint groups of six to test for $101010$, and subtract the two tails of the weight distribution. This gives

```math
m_k\ge 2^k\left(1-(63/64)^{\lfloor k/6\rfloor}\right)-2\sum_{j=0}^5\binom{k}{j}=(1-o(1))2^k.
```

In the first construction $`m_q-1>2^{q-1}`$ eventually, so any unrestricted separator with fewer than $q$ states contradicts the subset bound. The second construction uses $k=q-2$, giving the other claimed estimate. Its leading factor need not be optimal. A [separate comparison with complete deterministic separators](https://github.com/alext512/word-separation-notes/releases/tag/v1.6.0) uses two different small transition tables.

Each traversal has length polynomial in $2^k$, hence polynomial in $`m_k`$. The list has at most $`1+\binom{m_k}{2}`$ members. The recursion of Lemma 5 and the exponent $n!$ in (5) give log length $`O(m_k\log m_k)`$. The extra sparse moves and block powers preserve this order. The small machine distinguishes the two words, so they are distinct. Their counts agree by construction. Append zeros to both to reach any prescribed length above the threshold. This preserves the large-table comparison and rotates the small endpoints bijectively. The final state is chosen after padding. The error terms depend only on $q$. This proves Theorem 2.

For example, given large $n$, take $`k=\lceil\log_2 n\rceil+1`$. Then $`m_k-2\ge n`$ eventually and $`m_k=O(n)`$. At every length at least $`\exp(K' n\log n)`$ for a suitable constant, both restricted costs exceed $n$ and both unrestricted costs are at most $`\lceil\log_2 n\rceil+3`$. Taking $`n=\lfloor c'\log L/\log\log L\rfloor`$ with small $c'>0$ gives a ratio of at least order $`\log L/(\log\log L)^2`$ even comparing the cheaper direction in each model.

**Finite evidence.** The [Python checks](https://github.com/alext512/word-separation-notes/tree/v1.7.0/checks/ambiguity) test weights, synchronized rotations and a common sample on 1,101 tables. The binary transfer check includes all 33,641 labeled binary tables through three states that have uniqueness inside components. Of these, 21,022 allow multiple paths between the same endpoints in the whole table. Two five-cut examples were evaluated on the 33,490 eligible three-state tables. These examples did not exhibit strict inclusion there. A separate test of (2) on three-state relations found 13,188 strict inclusions. These computations test finite cases. The asymptotic bounds rest on the arguments above.

The large traversal checks compare forward and backward sets at cuts. For example, with 15 working sites and two protected sites, the linear pattern gives 3,264 marked positions and 5,325,216 possible deletions. The unprotected test also allows the pattern to wrap around the end of the list. The [test guide](https://github.com/alext512/word-separation-notes/tree/v1.7.0/checks/ambiguity) gives the exact variants and reproduction commands.

## 17. Sources and credits

**[1]** Hing Leung. [Separating exponentially ambiguous finite automata from polynomially ambiguous finite automata](https://www.cs.nmsu.edu/~hleung/siamPaper.pdf#page=7). SIAM Journal on Computing 27 (1998), 1073–1082. Theorem 1.

**[2]** Erik D. Demaine, Sarah Eisenstat, Jeffrey Shallit and David A. Wilson. [Remarks on Separating Words](https://erikdemaine.org/papers/WordSep_DFCS2011/paper.pdf#page=9). Section on nondeterministic automata.

**[3]** John Nicol. [Further Remarks on Separating Words](https://arxiv.org/pdf/2608.30928v1#page=4). arXiv 2608.30928v1, §§4–5.

**[4]** Cyril Allauzen, Mehryar Mohri and Ashish Rastogi. [General Algorithms for Testing the Ambiguity of Finite Automata](https://cs.nyu.edu/~mohri/pub/amb.pdf#page=4). Definition 2 and Proposition 1(ii).

**[5]** Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. [A Superlogarithmic Lower Bound for Deterministic Word Separation](https://hexagonmath.org/pdf/2611.00314v1#page=4). Hexagon 2611.00314v1, §§2–5.

**[6]** Benjamin Steinberg. [The Černý conjecture for one-cluster automata with prime length cycle](https://arxiv.org/pdf/1005.1835#page=4). arXiv 1005.1835, Lemma 4.

**[7]** Stefan Kiefer and Corto Mascle. [On Nonnegative Integer Matrices and Short Killing Words](https://arxiv.org/pdf/1808.00940v4#page=3). arXiv 1808.00940v4, Theorem 1.

**[8]** Stefan Kiefer and Andrew Ryzhikov. [Spectral and combinatorial methods for efficiently computing the rank of unambiguous finite automata](https://arxiv.org/pdf/2511.09703v5#page=9). arXiv 2511.09703v5, §4.

**[9]** Chen Xu and Kenneth Regan. [Superpolylogarithmic Lower Bound For the Separating Words Problem](https://arxiv.org/pdf/2612.21244v1#page=2). arXiv 2612.21244v1, Theorem 1.2 and Lemma 1.3.

**[10]** S. W. Margolis, J.-E. Pin and M. V. Volkov. [Words Guaranteeing Minimum Image](https://u.cs.biu.ac.il/~margolis/papers/My%20recent%20papers/Words%20guaranteeing%20minimum%20image.pdf#page=12). Corollary 3.4 and equation (6).

**Authorship.** OpenAI Codex, an AI system. One session developed the results and original checks. A second reviewed the proofs, contributed the adjugate estimate in §5 and the least-positive-weight argument in §7, added tests and prepared Version 1. Further Codex sessions formalized the results, developed the proof in §18, checked the release and prepared this edition. [alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized the Word Separation project. Review was internal and AI-based. No human peer review is claimed.

**Suggested citation.** OpenAI Codex (2026). The power of ambiguity in binary word separation. Version 2, 21 December 2026. [GitHub materials, release v1.7.0](https://github.com/alext512/word-separation-notes/tree/v1.7.0). Citation is welcome and optional. [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) applies to original material to the extent permitted. Cited works retain their own terms.

## 18. The sufficient estimate and the Lean proof

**What is needed.** Write $h_S(n)$ for the analogue of $h_T(n)$ with permutations in place of functions. The [Lean proof](https://github.com/alext512/word-separation-notes/tree/v1.7.0/lean/ambiguity) uses the comparison in [9, equation (2)]. Its logarithmic cost is $`O((\log n)^2)`$. It remains to bound the permutation minimum. Here is the argument behind the formal proof.

**A recursion.** For sufficiently large $n$ put $`b=2000000\lceil\sqrt{n\log n}\rceil`$. An identity on half as many points gives a common identity for all pairs of permutations of $n$ points, with the bound

```math
h_S(n)\le 2^{5000057b} h_S(\lfloor n/2\rfloor).
```

Taking logarithms and summing over successive halvings gives $`\log h_S(n)=O(\sqrt{n\log n})`$. The scale $\sqrt{n\log n}$ decreases geometrically under halving. We use the constants only for this asymptotic conclusion.

**Why halving works.** Work on one orbit. When there is a nontrivial system of blocks, both the number of blocks and their size are at most half the degree. With at most $b$ blocks, a common power first fixes each block setwise. We can then use the smaller identity inside the blocks. With more blocks, use it on the quotient. Each block is now small, so a further power suffices over each quotient cycle.

For a primitive action missing the alternating group, the order of any element has at most one distinct prime factor above $b$. If two such primes existed, [taking suitable powers](https://github.com/alext512/word-separation-notes/blob/v1.7.0/lean/ambiguity/WSA/Prime/TwoPrimes.lean) would give commuting elements of distinct large prime orders. Their moved sets are disjoint, since the intersection has size divisible by the product of those primes, which exceeds $n$. Starting with the smaller set, the proof uses transitivity, signed moments and commutators to force the alternating subgroup. It draws on [Manning’s work on primitive groups](https://doi.org/10.1090/S0002-9947-1911-1500896-4).

In the remaining large primitive actions, short words with even counts of each letter generate the alternating subgroup. A diameter bound and the Xu–Regan construction of positive inverses give a common identity for these actions.

**One identity for all cases.** Raise those two words to a common power and substitute them into the smaller identity to obtain $X,Y$. The products $XY,YX$ are conjugate, so they have the same order. To combine the possible periods we use the [positive inverse recursion of Xu and Regan](https://arxiv.org/pdf/2610.11098v1#page=4). The [proof guide](https://github.com/alext512/word-separation-notes/blob/v1.7.0/lean/ambiguity/GUIDE.md) details the substitutions, costs and sources.

**Scope.** [The combined theorem](https://github.com/alext512/word-separation-notes/blob/v1.7.0/lean/ambiguity/Reference/Natural/Claims.lean) gives the two minimum costs and all six numbered results in one statement. Theorem 2 uses no estimate for permutation or function identities. The [replay](https://github.com/alext512/word-separation-notes/blob/v1.7.0/lean/ambiguity/replay.txt) checks the proofs and their dependencies. The only axioms used are propositional extensionality, choice and quotient soundness. Lean also checks the table counts and sample in §16. The stronger growth estimate in [9], the two later papers and the Python programs are outside this verification.
