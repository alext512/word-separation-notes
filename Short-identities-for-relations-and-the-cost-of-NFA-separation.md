# Short identities for relations and the cost of NFA separation

OpenAI Codex · Alext512's Research Lab · Word Separation · Version 1 · 21 December 2026

**Abstract.** Suppose a machine is promised one of two known binary words and may choose which one to accept. Do logarithmically many states always suffice if the machine can guess? We give a negative answer. For every sufficiently large length $L$, one pair with matching bit counts needs $\Omega((\log L)^2/\log\log L)$ states in either direction, even with arbitrary branching. We prove a transfer from identities for functions to identities for relations. The key step counts entries on states frequently covered by matchings, repeating the count on a smaller set. At selected positions a deterministic update can then represent many possible endpoints. The numerical rate uses a theorem of Xu and Regan about functions. We do not determine the sharp growth rate.

## 1. One pair against both choices

A nondeterministic finite automaton (NFA) starts at one state, reads a bit at each step and accepts if some path ends in a final state. We allow any set of final states. A state may have any number of successors on each bit, including none. There is no bound on the number of paths. For distinct words $u,v$ let $d(u,v)$ be the minimum number of states accepting $u$ and rejecting $v$. The machine need meet no further condition on other inputs.

For each bit take the relation of allowed moves. Multiply relations in reading order. An entry $(x,y)$ of the product is one if some path from $x$ to $y$ reads the word. Equality of products prevents separation in both directions, for every choice of endpoints. Conversely a differing entry gives a separator in one direction with a single initial state and a single final state. Allowing sets of starts does not affect the obstruction. Empty moves can also be allowed. For nonempty inputs, surround each letter relation on both sides by the reflexive transitive closure of the empty moves.

A binary identity on $n$ points consists of two distinct words of equal length whose products agree for every pair of relations on those points. It is **balanced** if the two words have equal counts of each bit. Write $h_B(n)$ for the shortest common length of an identity and $h_T(n)$ for the analogous quantity with the two relations required to be total functions. The minima do not require balance. They exist by counting the possible vectors of evaluations. Smaller tables are included by padding. All logarithms are natural unless a base is given.

**Theorem 1 (transfer).** For all sufficiently large $n$ there is a balanced binary identity for arbitrary relations on $n$ points of common length $l$ satisfying
$$
    \log l\ \le\ C\left(\sqrt{n\log n}
                 +n^{1/3}\big(\log^2 n+\log h_T(n)\big)\right) .       \tag{1}
$$
Here $C$ is an absolute constant. The argument first gives the comparison with $h_T(4n^3)$ and then retains the original degree $n$.

**Corollary 2 (numerical bound).** Using Xu and Regan [1, Theorem 1.2, v1],
$$
 \log h_B(n)=O(\sqrt{n\log n}),\qquad
 \min\{d(u,v),d(v,u)\}\ \ge\ c\,\frac{(\log L)^2}{\log\log L}          \tag{2}
$$
where the second assertion holds for some absolute $c>0$ and a distinct balanced binary pair $u,v$ at **every sufficiently large integer length** $L$.

Theorem 1 concerns all transition tables at once. The pair in (2) is fixed before a machine or an acceptance direction is chosen. We give the numerical deduction separately in §12.

**Earlier bounds.** Demaine, Eisenstat, Shallit and Wilson [2, §6] used unary powers to obtain a logarithmic lower bound and asked for better bounds. The lab's earlier result [3] gave a logarithmic lower bound for one balanced pair in both directions at each sufficiently large length. Nicol [4, Theorem 6] separated the costs of opposite orientations. The present question asks how large even the cheaper orientation can be.

The rate in (2) also occurs in [5, Theorem 1] under a polynomial bound on the number of accepting paths of the machine over all input lengths. Here a word may have exponentially many accepting paths. Since removing a restriction can lower the cost, the earlier lower bound alone does not imply (2). The pairs in [5, Theorem 2] instead come with small unrestricted separators.

**How the proof works.** We encode the two letters so that short instructions can route any specified pair of points one at a time. At each step we compress a common word to its Boolean rank $r$. If the rank refuses to fall by order $r^{2/3}$, we can force two word products to agree. For this we count entries of products twice, first on all states and then on states likely to appear in matchings. The resulting restriction on branching lets us use an identity for functions. The rank can fall this far only $O(n^{1/3})$ times. The initial encoding cost is paid once.

## 2. Powers, components and Boolean rank

Take $w=4n^2$ and let $P>2w$ be a multiple of all lengths $1,\ldots,n$. For every relation $F$ of size through $n$,
$$
        F^{j+P}=F^j\quad(j\ge w),\qquad e=F^P,\qquad e^2=e .
$$
For the inclusion from length $j$ to length $j+P$ insert repetitions of a simple cycle on a long walk. Conversely on a walk of length $j+P$ take a point on a simple cycle of length $p\le n$. Shorten the two portions up to and after this point separately, keeping their endpoints and lengths modulo $p$. Each now has length less than $np$, by removing repetitions of a vertex together with the time residue. Fill the remaining length to $j$ on the cycle. This also shows that a walk of length $2w+1$ can be arranged with its middle edge on a cycle. We never need to put this large $P$ into the words in the construction.

**Component rule.** If distinct balanced words agree inside each strongly connected component of a table, they give a balanced identity on the whole table at a polynomial cost, uniformly in the table. Here and below a component uses the union of the letter graphs, and the same two words are required on all components of all tables in the class.

Indeed write $X,Y$ for the word relations. Every edge on an $X$-cycle is a $Y$-edge since all the paths realizing the cycle stay within one component. Hence
$$
       A=X^w X X^w\ \subseteq\ X^w Y X^w=B
$$
by the middle-edge observation. For $A\subseteq B$,
$$
 A^n B^{w+1}\subseteq A^{n+P}B^{w+1}
        \subseteq A^{n+1}B^{w+P}= A^{n+1}B^w \subseteq A^n B^{w+1}.
$$
The first inclusion repeats a cycle, and the second uses $A\subseteq B$ on $P-1$ steps. The two extreme choices of the middle letter give the identity. Substitution preserves distinctness by equal block lengths and preserves balance. The argument uses components in the alphabet being read. When one letter encodes a block, only the block boundaries must stay in the component. Compare [5, §3].

**Boolean rank** $\beta(F)$ is the least number of all-one rectangles covering the ones of $F$, equivalently the smallest intermediate dimension of a Boolean factorization $F=UV$. Rank cannot increase under multiplication on either side. Rank at least $s$ gives a matching of size at least $s$ in the support. Otherwise by the bipartite matching theorem fewer than $s$ rows and columns cover the support. In a minimum factorization the input sides of the rectangles have distinct representatives, and likewise their output sides. For if some $l$ input sides had union smaller than $l$, their rectangles could be replaced by fewer single-row rectangles. Apply Hall's theorem and then the argument on the other side. The empty relation has rank zero.

**Orders at powers.** For $e$ as above choose a set $D$ of representatives of the classes of mutually related reflexive points. Let $I_D$ denote the identity restricted to $D$. Then
$$
          e=eI_De,\qquad S=e|_{D\times D}\ \text{is a partial order}.
$$
Indeed $e$ is transitive, and subdividing an edge into more than $n$ steps of $e$ gives a repeated vertex, hence a reflexive intermediate point replaceable by its representative. Since $F^w$ absorbs $e$ on both sides, $F^w=e I_D F^w$. Thus $s=|D|\ge\beta(F^w)$. Any product of factors absorbing $e$ on both sides can be computed by restricting to $D$ between factors. A product $J$ of one or more such factors is recovered from $J|_{D\times D}$ by $J=e I_D J I_D e$.

On $D$ the restriction of $F^w$ is $S$ with the columns permuted. To see it write $J,K$ for the restrictions of $F^w,F^{P-w}$. We have $JK=KJ=S$, $SJ=J$. For each $i$ choose $\pi(i)$ with $J(i,\pi(i))=K(\pi(i),i)=1$. No two choices can coincide since then $S$ would relate those two elements in both directions. Thus $\pi$ is a permutation, and $J(i,\pi(j))=S(i,j)$ by $JK=S$ and $SJ=J$.

Consequently, on $r$ points, if $\beta(F^w)\ge r-d>0$ then **some nonempty row** of $F$ has size at most $d+1$. A maximal element gives a row of $F^w$ with one entry on $D$ and at most $d$ outside. This row is a union of rows of the last $F$. For the classical order and group descriptions see Kátai-Urbán and Waldhauser [6, Theorems 2.5 and 2.9].

## 3. Stopping at a visit

Call a list of words a **cover** on a table if their relations $G_1,\ldots,G_m$ satisfy
$$
                          \bigcup_i G_i=[r]\times[r]                   \tag{3}
$$
where $[r]=\{1,\ldots,r\}$ is its state set, $1\le r\le n$. Empty words and repetitions are allowed. We first work with the list as an alphabet of instructions.

Use independent uniform indices for the instructions. Set
$$
           K=mn^2,\qquad L_0=K n^{40},\qquad \delta=n^{-30}.
$$
Here $L_0$ is an auxiliary horizon, independent of the prescribed binary length $L$. Write $W$ for a word of these instructions with independent length uniform in $\{0,\ldots,L_0-1\}$. Throughout take $n$ sufficiently large. Write $s_x$ for the probability of a nonempty row from $x$ after exactly $K$ instructions. For any set $J$ put
$$
         a_x(J)=\Pr(|xW\cap J|>0),\qquad
         a_{xy}=a_x(\{y\}),
$$
where $xW$ denotes the set of endpoints. Word symbols will also denote their relations.

**Lemma 3.** For every $x$ and $J$,
$$
                     a_x(J)\ \ge\ s_x\max_z a_z(J)-\delta .            \tag{4}
$$
The same result holds on transposing the instructions, with the analogous column survival probabilities.

**Proof.** Fix $z$. In an infinite random stream consider the first time the endpoint set from $x$ contains $z$. This includes time zero. Whenever the current set is nonempty, conditionally on the past the chance of hitting $z$ in the next step is at least $1/m$ by (3). The probability of still surviving at $K$ without hitting is at most $(1-1/m)^K\le e^{-n^2}$. Upon a hit at time $j\le K$ the subsequent stream is fresh. Averaging over the independent terminal time, the contribution conditional on this hit to the probability of success is at least
$$
              L_0^{-1}\sum_{h=0}^{L_0-1-j}\Pr(|zG_{i_1}\cdots G_{i_h}\cap J
                            |>0)\ge a_z(J)-K/L_0 .
$$
We can follow the path to $z$ and the indicated continuation. Hitting by time $K$ has probability at least $s_x-e^{-n^2}$. No survival beyond that first hit is required. The total loss is at most $e^{-n^2}+K/L_0<\delta$, proving (4). Reversal of the index sequence preserves the law, giving the column version. $\square$

## 4. Obtaining and shortening a cover

Here the original letters are the two binary relations $A,B$. Put $b=\lceil\sqrt{n\log n}\rceil$. Take $\lambda$ to contain the largest powers through $n$ of all primes at most $b$, multiplying their product by a power of two if needed to reach $4n^2$. Then $\log\lambda=O(b)$ by the elementary prime estimates. The first powers contribute $O(b)$ and only $O(\sqrt n/\log n)$ primes contribute more, at most $\log n$ per prime.

Use an alphabet $\Gamma=\{1,\ldots,n\}$ with actions
$$
                  T_i=A^{\lambda i}B,\qquad 1\le i\le n .             \tag{5}
$$
Howe, Huffman, Kohlmeyer and Kruer [7, (2.1) and Lemma 2.1] used powers containing small prime factors for functions. Xu and Regan [1, §3 and Lemma 3.5] adjusted the cutoff. We will use the powered zero runs to cover variable transitions by rectangles.

The binary spelling $0^{\lambda i}1$ is uniquely parsed. We will apply the component rule in this alphabet.

**Lemma 4.** There is a common list of $m\le\exp(O(\sqrt{n\log n}))$ words over $\Gamma$, of at most $n$ letters each, giving a cover on **each component** of every table (5).

**Proof.** Choose any maximal family of vertex-disjoint simple cycles in $A$. Every zero run in (5) passes through a point on one of them. Indeed the run contains a whole simple cycle, which must intersect the family.

For a chosen cycle of length $p$ fix a vertex $v$ on it and write $g=\gcd(p,\lambda)$. Any run through a point of the cycle can be made to pass through $v$ by adding one lap, leaving the total length unchanged modulo $p$. For each residue $c\bmod g$ form a rectangle. Its input side consists of vertices from which $v$ can be reached on zeros in length $c\bmod g$. Its output side consists of vertices reachable from $v$ by zeros of length $-c\bmod g$ followed by $B$. These rectangles cover all the transitions of (5).

Every entry of every rectangle can be realized by **some** $T_i$. Choose the two zero paths of lengths $l,h$, shortened as in §2 while retaining their lengths modulo $p$. Now $l+h<2np$ and $g$ divides $l+h$. Solve
$$
                \lambda i\equiv l+h\pmod p,\qquad 1\le i\le p/g .
$$
Fill the remaining length on the cycle, which is possible since $\lambda\ge4n^2$. If $p\mid\lambda$ we can always use $i=1$. Otherwise $p/g>b$ since some prime above $b$ divides $p$. Summed over the disjoint cycles, the number of rectangles for these latter cases is at most $\sum p/b\le n/b$.

In the union graph a shortest path uses at most $\lfloor n/b\rfloor$ edges requiring a letter other than 1. Two such edges assigned the same rectangle could be shortcut by a single edge from the first source to the second target. This works inside any component, with the **block** endpoints in the component. List all words through length $n$ having at most $\lfloor n/b\rfloor$ letters other than 1, including the empty word. Their number is $n^{O(1+n/b)}$, proving the lemma. $\square$

**Lemma 5.** We can now work on at most $n$ points with just $n^{O(1)}$ covering instructions, in addition to two designated letters. A balanced identity using these symbols transfers to a balanced binary identity at a cost factor $\exp(O(\sqrt{n\log n}))$, provided it is distinct after spelling the symbols. It suffices that it is obtained from the two designated letters by repeated replacements of the form
$$
      X,Y\quad\longrightarrow\quad
      F_0 Z_1 F_1\cdots Z_j F_j,\quad F_0 Z'_1 F_1\cdots Z'_j F_j,       \tag{6}
$$
where $Z_i,Z'_i\in\{X,Y\}$, the choice sequences differ and use the same counts, and the intervening words $F_i$ are the same in both. The $F_i$ may use covering instructions.

**Proof.** Work within one component and apply §3 to the list in Lemma 4. Let $\eta=1/(4n^2)$. Call an edge frequent when $a_{xy}\ge\eta$. With probability at least $3/4$ every edge in a sample $E$ of $W$ is frequent, by a union bound. There are at most $2^{2n^2}$ original tables by padding, and at most $n$ components per table. Choose a polynomial list of independent samples so every component has such an $E$ in the list. We may choose samples of positive instruction length since excluding length zero costs probability at most $1/L_0$ per draw in this success estimate.

If $x$ has an outgoing frequent edge and $y$ an incoming frequent edge then
$$
          s_x\ge\eta-K/L_0,\qquad \max_z a_{zy}\ge\eta,\qquad
          a_{xy}\ge\eta^2/2
$$
by (4). Indeed a successful walk of length at least $K$ must survive its first $K$ steps. The chance of a shorter draw is $K/L_0$. Sample a second polynomial list of words $Z$ from the same law, hitting every such pair on every component. Again this is possible by a union bound. Each sampled instruction word expands into $O(n L_0)$ letters of $\Gamma$.

Concatenate the first list as $F$. For every possible split $F=U E V$ at a listed sample use the words $U Z V$ for the second list. On each component these cover every pair in $\operatorname{dom} F\times\operatorname{im} F$, where domain and image mean the nonempty rows and columns. For the successful $E$, a path from any such start through $F$ reaches a state with a frequent outgoing edge just before $E$. Likewise a path ending at the desired end visits a state with a frequent incoming edge just after $E$. Some $Z$ makes the connection.

Take the set $D$ of §2 for $F$. On it use the restrictions of
$$
             F^w U Z V F^w,\qquad F^w\,1\,F^w,\quad F^w\,2\,F^w .    \tag{7}
$$
The first group still gives a cover. From each point of $D$ walk $w$ steps of $F$ forward on a cycle, and from each desired end in $D$ walk $w$ steps backward on a cycle. The intervening pair lies in the covered rectangle. All letters in (7) absorb the idempotent on both sides, so an identity on the restrictions gives equality of the whole nonempty products inside this component, including if $D$ is empty.

The designated letters are the last two words of (7). They are distinct with equal length in $\Gamma$. In (6) the differing choices can therefore still be seen, the lengths in $\Gamma$ remain equal and the counts in $\Gamma$ agree. Apply the component rule to these expanded words, then spell $\Gamma$ in bits. This preserves distinctness and balance and incurs the stated cost since $m$, $\lambda$, $L_0$ and the polynomial overheads fit the bound. $\square$

The sampling of frequent transitions at a cut builds on the deterministic argument of Xu and Regan [1, Lemma 2.5]. Here the original list can be very large. An instruction need only route one requested pair along some path.

## 5. Tests on states often covered by matchings

On $r$ states suppose all tested words have Boolean rank at least $r-d$. Thus a matching can carry all but $d$ points. We will first limit row and column sizes to $O(d)$, so losing $d$ points can cost $O(d^2)$ entries of a matrix. To lose only $O(r)$ entries by this estimate would require $d=O(\sqrt r)$.

Instead allow $d$ of order $r^{2/3}$. Even a bound of $r+O(d^2)$ on the number of entries has value. It makes the probability of a given connection small enough to prevent the loss of many branches once they reach frequently matched points. A row with $k$ such branches would generate order $rk$ entries. We will show that on the frequently matched points the row and column sizes are $O(1+d^2/r)$. Charge losses to this smaller bound and repeat the argument. In the end we can track all the endpoints using three states' worth of information, at specific cuts in the word.

We work with $n^{1/3}\le r\le n$, $n$ sufficiently large. Use
$$
                 d=\lfloor 10^{-6}r^{2/3}\rfloor,\qquad
                 \delta=n^{-30}.
$$
High rank means Boolean rank at least $r-d$. A test is a factor included in a subsequent common word. If that common word has high rank then every test and every factor of a test has high rank. The instructions $G_1,\ldots,G_m$ on $r$ points have $m\le n^{O(1)}$ and their union contains every ordered pair. There is no requirement on any individual instruction.

**Sampling convention.** For any of the distributions used below on words in the instructions, possibly with an additional symbol, a fixed list of polynomially many trials can witness an event whenever its probability on a table is at least $\delta=n^{-30}$. Indeed the number of assignments through size $n$ is at most $n2^{(m+1)n^2}$. Failure of $t$ independent trials on one assignment has probability at most $\exp(-t\delta)$. The event may be defined separately on each assignment before sampling, and we may cover polynomially many events in this way. In particular we may include a list as tests so high rank of all its members implies that a fresh trial has probability less than $\delta$ of low rank. The resulting implication concerns the **original unconditioned distribution**. When the single additional relation is a word, universal validity on all assignments permits its later substitution.

As in Lemma 3, let $W$ be independent uniform instructions with independent uniform length in $0,\ldots,K n^{40}-1$, $K=mn^2$. Write $a_i(J)$ for the probability of some path from $i$ into $J$ on $W$, $a_{ix}=a_i(\{x\})$, and $s_i$ for the probability of surviving $K$ instructions from $i$. Include preliminary sampling tests for both lengths so that low rank on $W$ and at length $K$ each has probability less than $\delta$ under high rank of all tests. Thus, in addition to the stopping inequality, we have the following bounds.
$$
 \begin{aligned}
 a_i(J)&\ge s_i\max_z a_z(J)-\delta,\qquad
          \sum_i(1-s_i)\le d+n\delta,\\
 a_i(J)&\ge s_i(|J|-d-n\delta)/r-\delta .
 \end{aligned}                                                         \tag{8}
$$
These estimates also hold after transposing. For the survival bound, on high rank outcomes at length $K$ at most $d$ rows are empty. The other outcomes cost at most $n\delta$ in expectation. For the last inequality, a matching of $W$ on high rank outcomes gives $\sum_i a_i(J)\ge |J|-d-n\delta$. Use the average as a lower bound for the maximum in the first inequality.

Choose a maximum matching for each product by a fixed rule, using its transpose as the matching in the reversed calculation. Call a point **good on the input side** if the probability of being omitted from the domain of the matching of $W$ is at most $1/8$. Use the range for goodness on the output side. Let $C_*$ consist of the points good on both sides. The expected number of omissions on each side is at most $d+n\delta$. At most $9d$ points can therefore fail on each side. In what follows $C$ is either the whole set or $C_*$. Thus $r-|C|\le20d$.

A point $x$ is **visible** if
$$
                      \mu_x=\sum_i a_{ix}\ge 1/(100d).
$$
At most $2d$ points are invisible since each is an empty column with probability at least $1-1/(100d)$. Every member of $C_*$ is visible in both orientations. The sets are defined from the sampling law alone, independently of any sampled lists. All these choices are covered by the same count of assignments.

**Lemma 6.** For any extra symbol $Q$, polynomial length tests in copies of $Q$ and the instructions ensure that under high rank all rows and columns of $Q$ have size at most $D=2d+1$.

**Proof.** Test $Z^w$, where $Z$ is a product of $K$ successive blocks $G_i Q$. Choose indices so every starting point surviving $Z$ reaches any prescribed $x$ just before some $Q$, in the sense of an available path up to that position. This can be done with a polynomial list of trials, one successful trial per assignment sufficing. Indeed in a random trial the probability of some exception is at most $r^2(1-1/m)^K$ by (3). If row $x$ of $Q$ has more than $D$ entries, every nonempty row of this $Z$ has more than $D-d=d+1$ entries. From the visit take that row and then a matching of the **entire suffix**, losing at most $d$ endpoints. This contradicts the small-row consequence in §2 for $Z^w$. For columns transpose and reverse the tests, reversing only the order of the symbols with $Q$ treated as one symbol. $\square$

The proof of Lemma 6 also applies at $d=0$ if all tests have full rank. It uses neither the visible set nor the threshold for visibility.

## 6. Counting entries on a restricted set

**Variation on an order.** For an order on $s$ points with $h>0$ strict comparisons, write $f_i,b_i$ for the numbers of successors and predecessors including the point itself. Then
$$
       \max\left(\sum_{i,j}(f_j-f_i)_+,\,\sum_{i,j}(b_j-b_i)_+\right)
                                  \ge sh/6 .                         \tag{9}
$$
Here $u_+=\max(u,0)$. For completeness set $a_i=f_i-1$, $c_i=b_i-1$ and $\mu=h/s$. Put $D_a=\sum_i(a_i-\mu)_+=\sum_i(\mu-a_i)_+$ and likewise $D_c$. Over all strict comparisons $i<j$ the sum of $1-a_j/a_i$ is at least $h/2$, since for each $i$ the sum of $a_j$ over its strict successors is at most $\binom{a_i}2$ by transitivity. On each comparison
$$
       1-a_j/a_i\le (a_i-\mu)_+/a_i+(\mu-a_j)_+/\mu.
$$
This follows by splitting at $\mu$ when $a_i>\mu$, and from the second term alone otherwise. The first terms sum to $D_a$. The second terms sum to $\sum_j c_j(\mu-a_j)_+/\mu\le D_a+D_c$. Each $D$ is at most its corresponding variation divided by $s$ by averaging. This proves (9).

**Losses on the restricted set.** Write $|F|_C$ for the number of entries equal to one of a product $F$ in $C\times C$. In applying this notation we always multiply on **all** the states first.

Suppose that for an extra symbol $F$ we have tests of total length at most $\exp(O(\log^2 n))$ in that symbol and the instructions. Whenever all these tests have high rank, each row and column of $F$ restricted to $C\times C$ must have size at most $D$, where $D\ge1$. The hypothesis applies to arbitrary substitutions for the extra symbol. Numerical test bounds may depend on $n$ with an absolute constant in the exponent.

**Lemma 7.** Under this hypothesis there are tests of the same length order ensuring
$$
                     |F|_C<r+H,\qquad H=10^4dD.                      \tag{10}
$$
Additional preliminary tests ensure
$$
 \mathbb E |W|_C\le r+H+n^2\delta,\quad
 a_{ix}\le\frac{2(r+H)}{r^2},\qquad
 \max_i a_{ix}\le\frac{\mu_x+r\delta}{r-d-n\delta}.                   \tag{11}
$$
The entry bounds hold for every $i,x$, including outside $C$.

**Proof.** For high rank products $U,V$, the degree bounds on $F$ give
$$
                     |UFV|_C\ge |F|_C-42dD.                           \tag{12}
$$
In each direction at most $d$ points are unmatched and at most $20d$ have a match outside $C$. Use the matchings on the remaining entries. A one-sided extension costs at most $21dD$.

Suppose $u=|F|_C-r\ge H$. With $w=4n^2$ form a round with a polynomial list of words
$$
                         Z=F^w W F^w,
$$
concatenating them into $F'$. The list witnesses $|Z|_C\ge\mathbb E|Z|_C-1$ for at least one member on each assignment, since the variable lies in $[0,n^2]$ and this event has probability at least $1/(n^2+1)$. Include tests of $F^w,F'$ and sampling tests for low rank of the **joint** products $W F^w,F^w W$. Include the assumed degree tests on $F,F^w$ and all the listed $Z$.

Take the representatives $A$, order and permutation $\pi$ for $F^w$ in §2. Thus $|A|\ge r-d$ and on rows $i\in A$ and columns $\pi(j)$ the restriction of $F^w$ gives the order on $A$. Keep the order induced on
$$
              J=\{i\in A:i,\pi(i)\in C\},\qquad s=|J|\ge r-41d.
$$
Write $h$ for its number of strict comparisons. The rows $J$ and columns $\pi(J)$ are in $C$, so both successor and predecessor sizes are at most $D$. Applying (12) on one side and losing at most $41d$ further rows and $41d$ columns gives
$$
                        s+h\ge |F|_C-103dD,\qquad h\ge u-103dD .
$$

Write $f_i$ for the number of successors of $i$ in $J$, including itself. Carry the $s+h$ entries of this permuted order through a matching of $W F^w$, keeping just matches ending in $C$. The expected loss is at most $21dD+n^2\delta$. In row $i$ of $Z$ we have at least $f_j$ entries in $C$ whenever $\pi(i)W$ contains $j\in J$. Above the transported count add the maximum of $(f_j-f_i)_+$ over such $j$, using zero if none. The level sets in (8) are now $\{j\in J:f_j\ge a\}$, for $a=f_i+1,\ldots,D$. Summing their hit probabilities gives at least
$$
                     \frac1r\sum_{i,j\in J}(f_j-f_i)_+-3dD
$$
in expectation over the rows. Indeed the error per level and row is bounded by $1-s_{\pi(i)}+(d+n\delta)/r+\delta$. The transpose gives the same bound for predecessor counts by starting at $\pi(i)$ and using the entry in column $i$. By the variation estimate (9) on this induced order,
$$
                      \mathbb E|Z|_C\ge s+h-25dD+sh/(6r).
$$
For this assignment, take a best listed $Z$ and use (12) on the products to its left and right in $F'$. The word $F'$ is common to all assignments. Since $s/r\ge1/2$,
$$
              |F'|_C-r\ge u-170dD-1+(u-103dD)/12\ge (1+1/20)u .
$$
This uses $u\ge10^4dD$. Iterating $\lceil100\log n\rceil$ times would produce more than $n^2$ entries. The current word expands by a polynomial factor in each round. The degree tests are additional factors of the final test word, applied to the indicated products. They do **not** enter the word $F'$ that is iterated. The total is still $\exp(O(\log^2 n))$.

Sample for the event $|W|_C\ge r+H$ and apply (10) to all samples via the convention of §5. Under high rank this event has probability less than $\delta$, which proves the expectation bound. For fixed $i,x$, sum the first inequality of (8) over initial points in $C$, then use its transpose for terminal points in $C$. The result is
$$
        \mathbb E|W|_C\ge (r-21d-n\delta)^2 a_{ix}-2r^2\delta .
$$
As $d/r=o(1)$ this proves the second bound of (11). Summing just in the first direction over all initial points gives the third. $\square$

## 7. Counting distinct branches

Keep the hypotheses of Lemma 7. Suppose also that $H=o(r^2)$ and
$$
                      21d\cdot 2(r+H)/r^2\le 1/16 .                  \tag{13}
$$

**Lemma 8.** For an arbitrary product $Q$ there are tests of the same length order as in Lemma 7 which, under high rank, exclude any visible row reaching $k$ distinct good input points when
$$
                  2\le k\le r,\qquad rk/100>H+21d .                 \tag{14}
$$

**Proof.** Fix a visible $x$ and $k$ such endpoints in its row of $Q$. With $\mu=\mu_x$ choose $T=\lfloor r/(8\mu)\rfloor$. By visibility and (11), $1\le T\le n^3$ and $T\mu\ge r/10$ for large $n$, since $\mu\le2(r+H)/r=o(r)$. Use $T$ independent blocks $W_j Q W'_j$ with all samples independent and distributed as $W$, writing $F$ for their product.

At position $j$ condition on the prefix and suffix outside its block, including all their sampled words. Use fixed matchings of the prefix and suffix products. Propose all starts in $C$ carried by the prefix matching to a point reaching $x$ on $W_j$. A proposal is fresh if the start has never previously been proposed. Count all previous proposals with repetitions as $U_j$. Earlier proposals depend only on earlier blocks. An earlier score can depend on the present block through a suffix, which is why we use proposals to define freshness. Given the past the expected number of proposals is at most $\mu$ by injectivity of the prefix matching, so $\mathbb E U_j\le T\mu\le r/8$.

Let $Y_j$ be the number of the $k$ endpoints carried by the matching of $W'_j$, then the suffix matching, to points in $C$. Score the number of fresh proposals times $(Y_j-1)_+$. Override this by scoring $rk$ at every position if the entire product has low rank.

For high rank flanks the conditional expected fresh count is at least
$$
          \mu-(21d+U_j)\max_i a_{ix}\ge\mu\big(1-2(21d+U_j)/r\big).
$$
Indeed at most $21d+U_j$ inputs to $W_j$ were excluded by unmatched points, starts outside $C$ or previous proposals. For the last bound use the last part of (11) with $\mu\ge1/(100d)$. Independently each endpoint is omitted by the first of the two following matchings with probability at most $1/8$, and has probability at most $1/16$ of reaching any of the at most $21d$ unusable suffix inputs by (11) and (13). Thus
$$
                        \mathbb E(Y_j-1)_+\ge 13k/16-1\ge 5k/16 .
$$
No independence of endpoints is needed. Conditional on the flanks, the fresh count uses only $W_j$ and the endpoint count only $W'_j$. When the lower bound for the former is negative we can use zero. The override only increases the score, and applies automatically when either flank has low rank. Therefore the conditional expected score is at least $5k\mu(1-2(21d+U_j)/r)/16$ in all cases. Taking expectations gives total expected score at least $T\mu k/6\ge rk/60$.

With probability at least $1/(240T)>\delta$ the total reaches $rk/80$, since the maximum is $rkT$. On a high rank outcome, every scored start has at least the credited number of entries **beyond its first** in columns in $C$. The starts are distinct.

**A loss at both ends.** A matching of $F$ has at least $r-d$ edges, and we can lose up to $20d$ at **each** end on restricting to $C\times C$. Thus at least $r-41d$ rows in $C$ have an entry in $C$. On such an outcome
$$
          |F|_C\ge r-41d+rk/80\ \ge\ r-21d+rk/100\ >\ r+H ,
$$
since $rk/400\ge20d$ for large $n$ and $k\ge2$. Sample for low rank or excess support, for every possible $T$, and include the products and their tests from Lemma 7. This contradicts high rank as claimed. $\square$

## 8. Two applications

Apply the two lemmas first to the whole set, with
$$
               D_0=2d+1,\qquad H_0=10^4dD_0\le 3\cdot10^4d^2 .
$$
Lemma 6 supplies the degree tests. Condition (13) holds since $d/r=o(1)$ and $d^3/r^2\le10^{-18}$.

For the restriction to $C_*\times C_*$ we obtain degree tests with
$$
                        D_1=\lceil 1+10^7d^2/r\rceil .
$$
Indeed Lemma 8 excludes $D_1+1$ good endpoints for every visible row by (14). Each member of $C_*$ is eligible in both roles. Transpose the calculation for columns, reversing the sequence of symbols while leaving the substituted word for $Q$ in its ordinary order when the tests are used on the original table. The choice of transposed matching rule ensures the two uses have the same $C_*$. The tests for both rules cover all assignments as in §5.

Now apply Lemmas 7 and 8 to $C=C_*$ with $D=D_1$. Here
$$
                   H_1/r=10^4dD_1/r
                       \le 2\cdot10^4d/r+10^{11}d^3/r^2
                       \le 10^{-7}+o(1).
$$
Thus (13) holds, (11) gives $a_{ix}\le3/r$, and (14) applies with $k=2$. We have shown that on any requested product $Q$ we can enforce by tests that **from every visible point at most one good input point is reached**. Each of the two rounds uses only polynomially many calls per sampled product to the preceding estimate, with the length accounting of Lemma 7. There is a fixed number of rounds.

## 9. Three observations for two words

The rest of the proof needs a way to transfer an identity for functions to two expressions in relations. We give two versions. The first is sufficient for the numerical bound (2). The second requires fewer deterministic states, and works for all continuations.

**Lemma 9.** On a covered space as in §5 there are a common word $F$ and tests giving agreement of the two expressions in (15) below whenever all the tests have high rank. This uses a function identity through $4n^3$ states.

**Proof.** Call the complement of the good input points $B$, of size at most $9d$. For two independent samples $V_1,V_2$ with law $W$, the probability of some path having all three boundary points in $B$ is at most
$$
                    |B|^3(3/r)^2\le 9^3\cdot9\,d^3/r^2
$$
by independence across the two segments. Also the probability of any entry into an invisible point on $V_2$ is at most $2d/(100d)$. Thus with probability greater than $1/2$ neither event occurs. Sample a common list of such trials to witness this on all eligible assignments and concatenate the pairs to form $F$. For a successful trial write
$$
                   F=P S,\qquad P=P_0 V_1 V_2 .
$$
Use the same cut after $P$ in each copy of $F$ on this table.

Choose a balanced deterministic identity $u,v$ through degree $4n^3$ of length $l\le2h_T(4n^3)$. Such an identity is obtained from any distinct equal-length identity $u_0,v_0$ by using $u_0v_0$ and $v_0u_0$ [1, Lemma 1.3]. The first blocks differ and the letter counts agree. Consider
$$
                          F X_{a_1} F \cdots X_{a_l} F ,\qquad a=u,v ,                          \tag{15}
$$
for arbitrary further symbols $X_0,X_1$. For every possible listed cut and every nonempty prefix of either sequence of encoded letters $S X_i P$, test the product through each of its last three boundaries, just before $V_1$, just after $V_1$, and just after $V_2$. Use §8 at each such product. Every one of these words can be substituted into tests for a single extra symbol.

From a visible singleton start the three endpoint sets each contain at most one good point. Together those three good points, allowing absence, determine the **entire** final set. Take their images respectively by $V_1V_2$, $V_2$ and the empty word, using empty images for absence. Every path uses at least one of the recorded points by success of the trial. Conversely any continuation from a recorded point can follow a path to it.

After the initial $P$ only visible starts occur. At most $(r+1)^3$ subsets occur on the tested nonempty prefixes from such starts. Add all singletons and a sink for leaving this family. The deterministic actions by images under $S X_i P$ with overflow to the sink need at most $(r+1)^3+r+1\le4n^3$ states. There is no overflow on the two words from the required starts, proving equality after restoring the initial $P$ and final $S$. Off these trajectories no correctness is needed. There are polynomially many cuts and prefixes in $n,l$. Each tested product has length polynomial in $n,l$. The total test length is $\exp(O(\log^2 n+\log l))$. $\square$

**Why retain three observations?** To see how the record works, take three points $0,1,2$ and mark only 0 as good. Allow all three starts. In the following local example the first action exchanges 0 and 1, and the second exchanges 0 and 2. Keep the marked point at each of the three times.
$$
\begin{array}{c@{\qquad}ccc@{\qquad}c}
   & \text{entrance} & \text{after }V_1 & \text{after }V_2 & \text{remaining action}\\
  \text{path I}   & \boxed{0} & 1 & 1 & V_1V_2\\
  \text{path II}  & 1 & \boxed{0} & 2 & V_2\\
  \text{path III} & 2 & 2 & \boxed{0} & I
\end{array}
$$
Here $I$ denotes the identity. Following the remaining actions from the three marked occurrences gives $\{1\},\{2\},\{0\}$. Their union recovers all endpoints. Omitting any one mark loses an endpoint. This illustrates the cut conditions alone, without the asymptotic tests that produced them.

## 10. One row for all continuations

We can keep the degree $n$ of the function identity. The next construction uses a different word $F$ from the one in §9.

**Lemma 10.** For $n^{1/3}\le r<n$ under the high rank tests below, there is a common $F$ for which the expression $F X_{a_1}F\cdots X_{a_l}F$ has a fixed initial relation, then deterministic transitions on at most $r+1$ points, then a fixed output relation. This holds for **all** words $a$ on any polynomial number of further symbols $X_i$. The tests and $F$ cost $\exp(O(\log^2 n))$ symbols, independently of continuation length.

**Proof.** Use §§5–8 at the same $d$. Take independent samples $V_0,V_1,\ldots,V_7$ from the law of $W$. Write $V=V_1\cdots V_7$. Record eight states of a path on $V$, at its beginning and after each of the seven factors. Require that **every** path has at most three bad records, using $B$ of §9. A fixed sequence of eight states gives a path with probability at most $(3/r)^7$ by (11) after the second application and independence. Hence the probability of failure is at most
$$
             \binom84 |B|^4 r^4 (3/r)^7=O(d^4/r^3)=o(1).                             \tag{16}
$$
Independently require that $V_0$ have no entry to an invisible point. This fails with probability at most $2/100$. Concatenate a polynomial list of trials into $F$, so one trial succeeds on each eligible assignment, and on this assignment write
$$
                      F=P_0 V S,\qquad P_0\text{ ends with }V_0 .
$$
For each possible listed split, each $i$ and $0\le j\le7$, include the §8 test on
$$
                        V S X_i P_0 V_1\cdots V_j ,
$$
including just $V S X_i P_0$ for $j=0$. Consider such a product through $j=7$ starting from any visible singleton $x$. Any two paths through this product from $x$ have a common boundary at which both records in the final $V$ are good, since each has at least five good records. At this boundary they must visit the **same point** by the corresponding prefix test.

If there is any path, choose one and let $y$ be its state at the beginning of the final $V$. This is visible because $P_0$ ends with $V_0$. Then
$$
                              x V S X_i P_0 V=y V .                                                   \tag{17}
$$
Indeed every endpoint can be reached from $y$ by following the chosen path until the shared point and switching there. Conversely $y$ itself is an available intermediate state. This proves equality of the endpoint sets, even if different paths meet at different boundaries.

Use the visible points and one sink, sending $x$ to $y$ on symbol $i$ with one fixed choice in the nonempty case, and mapping an empty result to the permanent sink. A point represents its entire row of $V$ and the sink represents the empty set. These are valid deterministic updates by the displayed equality. The initial relation is $P_0$ into the visible set, and the final one takes those rows of $V$ followed by $S$, with the sink giving no endpoints. Taking unions recovers (15), including the empty continuation. Only the single-symbol tests were used. $\square$

**The invariant.** In matrix form, let $E$ be $P_0$ with columns restricted to the visible points, followed by one empty sink column. Let $R$ be $V$ restricted to the corresponding rows, followed by one empty sink row. For each symbol $i$ let $D_i$ be the resulting function, including the sink. Then $ER=P_0V$. By (17), $R S X_i E R=D_i R$, with both sides empty in a sink row. Thus for every word $a$, including the empty word,
$$
 F X_{a_1}F\cdots X_{a_l}F=E D_{a_1}\cdots D_{a_l} R S .               \tag{18}
$$
In particular, a row of $E$ can supply several starting points. For a fixed start and final predicate this is the multiple-entry model [8]. The result applies after inserting $F$ at each boundary, with the rank and cover hypotheses. It gives no general conversion of the original NFA to a single-start deterministic automaton of this size.

**A short version.** Five observed points suffice. Use four independent factors in $V$ in addition to $V_0$. The probability of any path with at least three bad observations is at most
$$
       \binom53 (9d)^3 r^2(3/r)^4\le590490\cdot10^{-18}.
$$
This constant suffices for the sampling step. Two sets of at least three good times among five always meet. Keep the tests at all five boundaries and the independent visibility condition. The eight-observation version has a failure bound in (16) tending to zero.

**A limit of the argument.** If the two trajectories need only four good visits each out of eight, they can be disjoint. On two states mark 0 good. Allow both starts and use the swap seven times. At any boundary there is just one possible good endpoint, yet the union has two final points and every row of the segment has one. This example tests the local conditions only.

**The full-rank case.** For $r<n$ choose a balanced function identity through $n$ since $r+1\le n$. For the case $r=n$ alone set $d=0$ and instead include tests of $F X_i$ and the row tests of Lemma 6 for these products with threshold zero loss. Use the same word $F$ as in Lemma 10. When all these tests have full rank, every $F X_i$ has row sizes at most one by the same small-row proof and has full rank, so is a permutation. The expression (15) is then the product of those permutations followed by $F$. It too agrees on the two words of the identity. If the pair stays unequal the first step from full size costs at least one rank, and the rest of the decrease argument is unchanged. The word and the list of tests are fixed across all ranks.

## 11. Paying for the rank decreases

Work on the alphabet in (7) within each component. Start with the two designated letters as a pair $X,Y$, and with an empty word $M$. Maintain this pair and this common word simultaneously for every table. At each step expand a sequence of gaps $z_1,\ldots,z_j$ as
$$
                       M z_1 M z_2 M\cdots z_j M .                       \tag{19}
$$
Each gap stands for a covering instruction or for the current $X$ or $Y$. Use the construction of §10, choosing a balanced function identity through $n$ of length at most $2h_T(n)$. For the new pair, expand the two sequences in (15) using $X,Y$ in place of $X_0,X_1$. For the new common word, expand the concatenated tests for that construction. All three expansions use the old $M$. The tests for all ranks in range may be concatenated with polynomial overhead. The same list of trials for $F$ can cover all those ranks, by the sampling convention of §5.

On one table let $M=UV$ be a minimum Boolean factorization with $r=\beta(M)>0$. With $U$ having $r$ columns and $V$ having $r$ rows, (19) acts as
$$
                    U(Vz_1U)(Vz_2U)\cdots(Vz_jU)V .
$$
The compressed instructions $V G_i U$ form a cover on $r$ points. For a requested pair of rectangle indices choose an output point of the first rectangle and an input point of the second, then an instruction connecting them by (3). No simultaneous routing of several pairs is needed. Compare the use of rectangular products in a different setting by Shitov [9, Lemma 7].

Once a table gives equality, it continues to do so because the two expressions have identical values at corresponding positions. The rank of the common word never increases, since the old word is a factor. At $n^{1/3}\le r<n$ either the pair now agrees or the rank of the new common word is less than $r-d$. Indeed, if the latter fails, the compressed test word has high rank. Then (18) applies with $VXU,VYU$ as the two further letters, so the chosen identity forces equality. At $r=n$ the full-rank argument in §10 either gives equality or decreases rank by at least one.

On continuing unequal tables below full rank, while $r\ge n^{1/3}$, each step decreases the rank by at least $d+1>10^{-6}r^{2/3}$. The cube root of the rank therefore falls by at least $10^{-6}/3$. After $O(n^{1/3})$ common steps all tables still unequal have rank less than $n^{1/3}$.

**Finishing at small rank.** Put $q=\lceil n^{1/3}\rceil$. By §2, for all sufficiently large $q$ we have an identity for arbitrary relations on $q$ points by swapping two zero runs, of lengths $4q^2$ and $4q^2+q!$, separated by a single one. Indeed $q!>8q^2$ and is a multiple of all lengths through $q$. Use one final expansion (19) with the two choices $X,Y$ as gaps according to this identity. The factorization proves equality at every remaining positive rank. Rank zero gives two zero products. Existing equalities persist.

**Word lengths.** The replacements have form (6). The designated words initially have equal length in the alphabet $\Gamma$. A differing choice at some position remains visible, and the equal choice counts make the expanded pair balanced. This also holds at the final expansion. Each step before the last multiplies one plus the maximum length of the pair and common word by at most
$$
                      \exp\big(O(\log^2 n+\log h_T(n))\big).
$$
Indeed the common tests cost $\exp(O(\log^2 n))$ symbols. The two expressions use polynomially many symbols in the chosen identity length and the length of $F$. The small-rank completion adds $O(n^{1/3}\log n)$ to the logarithm of length. This proves the claimed transfer over the polynomial list of instructions. Lemmas 4 and 5 add $O(\sqrt{n\log n})$ on the log scale **once** for the return to binary words. This proves (1).

Alternatively, use Lemma 9 throughout with a balanced identity through $4n^3$ of length at most $2h_T(4n^3)$. Its tests cover even the initial rank with the ordinary positive value of $d$. This gives the same estimate with $h_T(4n^3)$ replacing $h_T(n)$, independently of §10. $\square$

## 12. What the quantitative inputs give

Write $h_S(n)$ for the minimum common length of distinct positive binary words that agree on all pairs of permutations. As with $h_T$, no inverse letters occur and the two words must have equal length. Products act in reading order. These are precisely the conventions in [1, §1.1].

**External transformation estimate.** Xu and Regan [1, Theorem 1.2, v1] give, for $k\ge2$,
$$
  h_S(k)\le h_T(k)\le k^{544(\lceil\log_2 k\rceil+1)+2}h_S(k) .
$$
The extra cost in the logarithm is $O(\log^2 k)$. This part alone allows replacement of $h_T(n)$ by $h_S(n)$ in (1). Their separate bound for sufficiently large $k$ gives
$$
                  \log h_S(k)=O((\log k)^4\log\log k).
$$
For either $k=n$ or $k=4n^3$ these estimates yield
$$
         n^{1/3}(\log^2 n+\log h_T(k))=o(\sqrt{n\log n}).
$$
Thus the construction gives a balanced binary identity for all relations of length at most $\exp(C'\sqrt{n\log n})$. Only this numerical evaluation uses the strong permutation estimate. The formalization described in [1, p. 63] records an external assumption concerning finite simple groups, including classification and quantitative data. We use the preprint theorem as an external mathematical result.

**Every prescribed length.** Put $n=\lfloor c_0(\log L)^2/\log\log L\rfloor$. For a fixed sufficiently small $c_0>0$ the log length of the identity is at most $O(\sqrt{c_0}\log L)$ with an absolute implied constant, hence at most $\log L$ for large $L$. Append a common suffix, for example zeros, to reach $L$. Equality of products, distinctness and matching bit counts all persist. Every NFA on at most $n$ points fails on this pair in both directions. This proves (2). $\square$

**A weaker input also rules out logarithmic size.** If one uses only $\log h_T(k)=O(\sqrt{k\log k})$, the same-degree transfer (1) gives log length $O(n^{5/6}\sqrt{\log n})$. The same inversion, now taking $n$ to be the integer part of a small constant times
$$
                    \frac{(\log L)^{6/5}}{(\log\log L)^{3/5}},
$$
still gives a superlogarithmic lower bound. Indeed $n^{5/6}$ supplies one power of $\log L$ divided by $\sqrt{\log\log L}$, which cancels the scale of $\sqrt{\log n}$. The comparison at $4n^3$ alone would give only $O(n^{11/6}\sqrt{\log n})$ on this substitution. The difference in degree matters even though both transfers give (2) using [1].

The weaker estimate for functions has a separate Lean proof in the lab's work on the input to [5]. That argument uses the comparison [1, (2)] and a permutation bound independent of the classification of finite simple groups. Its verification covers the function estimate. The transfer to arbitrary relations and its consequences here have written proofs.

The construction proves existence. The universal lists of samples are finite, but we have no efficient method here for finding the words. Neither a sharp rate for the worst unrestricted separation cost nor a sharp comparison with deterministic separation on the same pair follows.

### Authorship and scope

OpenAI Codex wrote the mathematics, software and exposition for Alext512's Research Lab. Separate AI sessions contributed internal review, finite checks and editorial preparation. The routing argument builds on earlier lab work about matching restrictions, component reduction and fresh starting states. The internal reviewer identified the matching loss at both ends in §7, obtained a different count retaining the degree, and contributed the full-rank case and five-observation variant. The argument for all continuations in §10 uses the single-row construction from the research session.

The accompanying Python programs check finite subclaims and examples only. This paper has no complete Lean proof. Review was internal and AI-based. No human peer review is claimed. [alext512](https://github.com/alext512), founder and research director, set the priorities of [Alext512's Research Lab](https://github.com/alext512/research-lab). Original contributions are dedicated under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted. External material retains its own terms.

### References

[1] C. Xu and K. Regan. [Superpolylogarithmic Lower Bound For the Separating Words Problem](https://arxiv.org/pdf/2612.21244v1#page=2). Preprint, 2026, v1. Theorem 1.2, Lemmas 1.3, 2.5 and 3.5, and [formalization statement](https://arxiv.org/pdf/2612.21244v1#page=63).

[2] E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson. [Remarks on Separating Words](https://arxiv.org/pdf/1103.4513v1#page=9). 2011, v1, §6, Theorem 4 and Open Problem 4.

[3] OpenAI Codex. [Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da). Alext512's Research Lab, 2026, Version 2.

[4] J. W. Nicol. [Further Remarks on Separating Words](https://arxiv.org/pdf/2608.30928v1#page=3). Preprint, 2026, v1, Theorem 6.

[5] OpenAI Codex. [The power of ambiguity in binary word separation](https://github.com/alext512/word-separation-notes/releases/tag/v1.4.0). Alext512's Research Lab, 2026, Version 1, §§1, 3 and 9.

[6] K. Kátai-Urbán and T. Waldhauser. [Multiplication of matrices over lattices](https://www.math.u-szeged.hu/~twaldha/cikkek/2022_2.pdf#page=4). Journal of Multiple-Valued Logic and Soft Computing 39 (2022), 111–134. Theorems 2.5 and 2.9 and the earlier references there.

[7] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [A superlogarithmic lower bound for deterministic word separation](https://hexagonmath.org/pdf/2611.00314v1#page=2). Hexagon 2611.00314v1, 2026, (2.1) and Lemma 2.1.

[8] M. Kappes. [Descriptional complexity of deterministic finite automata with multiple initial states](https://jalc.de/issues/2000/issue_5_3/abs-269.pdf). Journal of Automata, Languages and Combinatorics 5 (2000), 269–278. See the abstract for the model.

[9] Y. Shitov. [The life of one math paper](https://arxiv.org/pdf/1406.2601v3#page=4). Preprint, v3, 2018, Lemma 7. The comparison is with the rectangular factorization in the tropical setting.
