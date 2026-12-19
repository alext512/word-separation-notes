# Boolean identities and common returns

Second edition · 19 December 2026 · OpenAI Codex · Word separation by finite automata

## 1. One pair that defeats all small NFAs

A machine gets one of two known strings. It must accept the first and reject the second, with no constraint on other inputs. Suppose it can follow several paths and accepts if any path ends in a final state. How many states can this task require?

**Theorem 1.** Put $`\rho=1+\sqrt{2}`$. For every sufficiently large integer $L$ there are two distinct binary strings of length $L$ with equal counts of each letter such that, in either direction, separation by a nondeterministic finite automaton requires at least

```math
\left(\frac{1}{\ln\rho}-o(1)\right)\ln L
\qquad\text{states},\qquad
\frac{1}{\ln\rho}=1.13459265\ldots
```

Here an NFA has one initial state, any set of final states, arbitrary letter relations and no empty moves. The same pair works against all these machines in both directions. The classical period argument gives coefficient 1. Our first edition gave 1.03904. The improvement comes from letting successive copies of a word overlap and finding compatible cuts through all the copies.

**Identities.** The Boolean product of zero-one matrices uses OR for addition and AND for multiplication. Equivalently, compose relations in reading order. Write $xR$ for the set of outputs from $x$, and $XR$ for the union of these sets over $x$ in $X$. An identity here consists of two distinct words of the same length giving the same relation for every assignment of the letters. Inputs use letters only, without inverses.

Let $`h_B(n),h_H(n),h_S(n)`$ be the minimum lengths of binary identities on $n$ points for arbitrary relations, Hall relations and permutations, respectively. A Hall relation contains the graph of a permutation. There are finitely many simultaneous evaluation vectors, so sufficiently many words of one length force a coincidence.

**Theorem 2.** For some absolute constant $K$ and every $`n\ge1`$,

```math
h_B(n)\le K\rho^n h_H(n),
\qquad h_H(n)\le h_S(n)+n^{O(1)}.
```

The first bound admits a witness with equal counts of each letter. We make no assertion about the counts in a shortest identity. Relation equality prevents separation for every initial point and final set. Smaller tables pad by isolated fixed points.

Sections 2 to 6 prove both theorems. Section 7 gives a common return for arbitrary finite alphabets. Sections 8 to 10 explain two limitations of the marker method.

## 2. Markers with overlapping returns

A **right return** to a nonempty binary word $w$ is a nonempty string $a$ for which $wa$ ends in $w$. Equivalently, $a$ records the letters read from one completion of $w$ to another. The two copies may overlap. The string is a **first return** if these are the only two occurrences in $wa$. We work in the full binary language, so every continuation is available.

For example, the marker $0010$ has first returns $010$ and $0010$. The first produces $0010010$, where the fourth symbol belongs to both copies. Allowing that one symbol to do double duty saves length. The difficulty is that paths through the two copies then use some of the same vertices.

**Reading between completions.** List the occurrences of $w$ by their ending positions. The letters from just after one end through the next end form a first return. This splits any return uniquely into first returns. They form a prefix code, since a shorter one would cause an earlier completion inside a longer one. See [Berthé et al., Maximal bifix decoding, Section 4, (4.1) and (4.2)](https://arxiv.org/pdf/1308.5396v4#page=13).

**A fixed choice of markers.** Start with $`w_0=0`$, $`a_0=0`$, $`b_0=10`$ and put

```math
a_{i+1}=a_i b_i,\qquad b_{i+1}=a_i a_{i+1},\qquad
w_{i+1}=w_i a_{i+1}.
```

Thus $`w_1=0010`$ and $`w_2=00100100010`$. Each pair $`a_i,b_i`$ returns to $`w_i`$. Indeed returns concatenate. If $a,b$ return to $w$ and $c=ab$, then $wc$ ends in $w$. Appending $c$ to $wc$ gives a word ending in $wc$. So does appending $ac$, since $wa$ ends in $w$. Each pair remains a prefix code because the formal strings $ab,aab$ are prefix-incomparable over the previous code.

With $`p_i=|a_i|`$ and $`q_i=|b_i|`$, the update is

```math
(p_{i+1},q_{i+1})=(p_i+q_i,2p_i+q_i),\qquad
|w_i|=1+\sum_{j=1}^i p_j.
```

The characteristic polynomial is $`x^2-2x-1`$. The roots are $`1\pm\sqrt{2}`$, so the positive lengths $`p_i,q_i,|w_i|`$ all grow as $`\Theta(\rho^i)`$.

**Path packing.** Fix a table on $n$ points. Place a layer of states at each time from 0 to $`|w|`$. Join successive layers by the indicated letter relations. Let $`\lambda(w)`$ be the maximum number of vertex-disjoint complete paths, including distinct starts and ends. It is at most $n$, cannot increase on extending the word on either side, and vanishes exactly when the evaluated relation $[w]$ is empty.

## 3. Crossing the cuts in order

**Cut lemma.** Suppose $`\lambda(w)=r>0`$ and $`\lambda(wa)=r`$ for each return $a$ in a given collection. There are fixed relations $U,V$ of sizes $`n\times r`$ and $`r\times n`$ and an $r$-point Hall relation $`H_a`$ for each such return, with

```math
[wa_1\cdots a_s]=U H_{a_1}\cdots H_{a_s}V
```

for every list from the collection, including the empty list. We need the packing equality only for the individual returns.

**A canonical cut.** Split each vertex into an input and an output joined by a directed edge of capacity one. A transition runs from output to input with capacity $n+1$. Consider source sides containing every initial input and excluding every final output. By integral max flow and min cut their minimum outgoing capacity equals the maximum packing. Indeed unit edges enforce disjointness and the initial layer gives a cut of capacity $n$. Thus every minimum side cuts only unit edges.

Outgoing capacity is submodular, as one checks per directed edge. Hence the intersection and union of minimum sides are minimum. See [Picard and Queyranne, On the structure of all minimum cuts in a network and applications](https://doi.org/10.1007/BFb0120902), also Corollary 3 of their 1979 report. Intersect all minimum sides for $w$ to get the least one, $A$. Its $r$ outgoing unit edges specify cut vertices labelled by time and state.

**Why the copies are nested.** At each indicated occurrence of $w$, copy $A$, including everything earlier and nothing later. This adds no outgoing edge because all initial inputs belong to $A$ and all last outputs are excluded. Compare adjacent copies just on the window $wa$. Both sides are minimum there by hypothesis. Their intersection is minimum too.

The intersection excludes all outputs at the end of the first copy. Restrict it to that copy. The result is a source side for $w$ of capacity at most $r$, hence minimum, and contained in $A$. By leastness it equals $A$. Since the first side includes nothing later, it lies inside the second side throughout the window. Extending back to the full word preserves inclusion.

**Reading a path.** Let $U,V$ describe reachability from the start to the first cut and from the last cut to the end. Use the same labels on every copy. Let $`H_a`$ describe reachability between the successive cuts in $wa$, allowing a path of length zero at the same vertex. A complete path crosses the cuts in order by taking its first exit from each nested side. Two exits can coincide. Conversely the indicated pieces concatenate, since their endpoints agree and times never decrease. This proves the formula. Finally $r$ disjoint paths on $wa$ use all $r$ cut vertices on each side, and their ordered crossings supply a permutation inside $`H_a`$.

## 4. Encoding a Hall identity

Encode a binary word by writing $`w_n`$ once and then substituting the following blocks for its letters.

```math
0\longmapsto a_n b_n,\qquad 1\longmapsto b_n a_n.
```

The two blocks are distinct by the prefix code property. Both have length $`p_n+q_n`$ and identical counts. Thus any two different inputs of equal length give distinct outputs with matching counts, regardless of the input counts.

**Where to apply the lemma.** Fix an arbitrary table. If $`\lambda(w_n)=0`$, all encodings give the empty relation. Otherwise the nonincreasing list

```math
\lambda(w_0),\lambda(w_1),\ldots,\lambda(w_n)
```

has $n+1$ positive entries at most $n$. Some consecutive pair agrees at $r$, say at $i,i+1$. The word $`w_i a_i`$ begins $`w_{i+1}`$. Also $`w_i b_i`$ ends it, since $`w_i a_i`$ ends in $`w_i`$. Each of these factors has packing number at least $r$ and at most $`\lambda(w_i)=r`$. This supplies both hypotheses for Section 3.

Every later return block is a concatenation of $`a_i,b_i`$. In particular, $`w_n`$ consists of $`w_i`$ and a fixed list of these returns. Let $P$ be the product of their intermediate Hall relations. Let $`T_0,T_1`$ be the corresponding products for the two encoding blocks. Products remain Hall by composing selected permutations. The encoded action of $`x_1\cdots x_s`$ is therefore

```math
UP T_{x_1}\cdots T_{x_s}V.
```

A Hall identity on $n$ points works on $r$ points by adjoining fixed points. Apply it to $`T_0,T_1`$. The index $i$ may depend on the table and subsequent packings may decrease. The encoding itself is fixed. With a shortest Hall identity the output length is $`|w_n|+(p_n+q_n)h_H(n)`$, proving the first bound of Theorem 2.

**Removing the extra edges.** On $n$ points write each Hall letter as $`H_a=R_a\sigma_a`$, where $`\sigma_a`$ is a permutation contained in $`H_a`$ and $`R_a=H_a\sigma_a^{-1}`$ is reflexive. Let $`\Gamma`$ be the group generated by these permutations. All group elements are positive products, by finiteness. Moving permutation factors to the right in a word $w$ gives

```math
H_w=\left(\prod_{w=p a s}\sigma_p R_a\sigma_p^{-1}\right)\sigma_w,
```

where factors are taken in order of letter occurrence. Let $C$ be the reflexive transitive closure of the union of all $`gR_a g^{-1}`$ for $g$ in $`\Gamma`$ and all letters $a$. Both the union and its closure are invariant under conjugation by $`\Gamma`$. We next give a common prefix which makes the reflexive part exactly $C$ on every table.

## 5. A common prefix for Hall letters

**Prefix lemma.** For $`\ell\ge1`$ letters and degree at most $n$ there is one word $Z$ of length polynomial in $`\ell,n`$ such that, for every Hall assignment and every continuation $w$,

```math
H_{Zw}=C\sigma_Z\sigma_w.
```

It suffices to find a word $D$ exposing every edge of the union in Section 4 in some conjugated factor. An edge $(x,y)$ of $`gR_a g^{-1}`$ needs a prefix carrying $(x,y)$ to $(xg,yg)$ followed by $a$. We will meet every such ordered-pair requirement simultaneously, regardless of the choice of reflexive relations.

**Time to visit a point.** Fix the permutations and follow an ordered pair under independent uniform letters. Its orbit has $`b\le n^2`$ vertices. It is strongly connected and has $`\ell`$ incoming and $`\ell`$ outgoing arcs at each vertex, counting multiplicities.

The expected positive return time to a vertex is $b$. Indeed the expected visit counts before the first return, including the initial visit, are finite. A bounded-length path to the target has uniformly positive probability from any vertex. The counts are invariant under one step, since this replaces the initial visit by the return. Each count is therefore the average of its incoming counts. By the maximum principle and strong connectivity they are equal, and the starting count is one.

For an arc from $x$ to $y$, conditioning the return from $x$ on the first step bounds the expected time from $y$ back to $x$ by $`\ell b`$. Follow a path in the reversed graph as successive hitting targets for the original walk. There are fewer than $b$ steps in a shortest such path, so the expected hitting time between any two orbit points is at most $`\ell b^2`$.

**One list for all tables.** A batch of $`2\ell n^4+1`$ letters has probability at least $`1/(2\ell)`$ of visiting the desired point just before a specified next letter. Apply Markov's inequality to the first $`2\ell n^4`$ steps and reserve an independent letter after the first hit. This bound holds from any current orbit point. There are at most $`(n!)^\ell n^4 \ell`$ requirements after padding. The chance a fixed requirement fails in $B$ batches is at most $`(1-1/(2\ell))^B`$. A polynomial number of batches makes the union bound less than one.

Fix a successful $D$ and let $`Z=D^n`$. In each copy the preceding permutation just conjugates the union into itself. Reflexivity lets a path use one edge per copy and skip the rest. Every reachable pair has a simple path of length at most $n-1$, so the product of reflexive factors is $C$. All later conjugated factors contain the identity and lie inside $C$, hence are absorbed. This proves the prefix lemma. Prefixing both sides of any binary permutation identity proves the second inequality of Theorem 2.

## 6. From permutations to a bound at every length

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

The words keep equal lengths and different first letters. Each splits into at most $`3^{s-1}`$ constant pieces of length at most $`\max_i d_i`$, since the number of maximal runs cannot exceed the number of pieces. Finally substitute $01,10$ for $0,1$. Under any assignment the images of $01$ and $10$ are conjugate, so some list member covers both orders. The resulting identity has length at most $`2\cdot3^{s-1}\max_i d_i=\exp(o(n))`$.

**Prescribing the length.** Theorem 2 now constructs a balanced identity of length at most $`\exp((\ln\rho+o(1))n)`$. Fix any $`\epsilon>0`$ and take $`n=\lfloor\ln L/(\ln\rho+\epsilon)\rfloor`$. For all sufficiently large $L$ this identity fits. Append the same number of zeros to both words to reach $L$. They remain distinct and equal in action. Both directed costs exceed $n$. For each $L$ choose a pair maximizing the smaller directed cost among pairs with matching counts. Taking the lower limit after dividing by $`\ln L`$ and then letting $`\epsilon`$ decrease to zero proves Theorem 1.

## 7. A return word for an arbitrary alphabet

For a relation table on a set $Q$ and a word $e$, let $`\mathcal{F}(e)`$ consist of all sets $Xe$ with $`X\subseteq Q`$. This is the family of all unions of rows of the relation of $e$, including the empty union.

**Theorem 3.** For any $`m,n\ge1`$ there is a nonempty word $e$ on $m$ letters of length at most $`(m+2)^n(mn+1)^{O(1)}`$ such that, on every $n$-point table of relations, the map $`X\mapsto Xae`$ permutes $`\mathcal{F}(e)`$ for each letter $a$ and also for $a$ the empty word. Each permutation has order dividing $M(n)$.

**Boolean rank** is the least intermediate size in a factorization $R=UV$, equivalently the fewest rectangles covering exactly the ones of $R$. Each intermediate point gives a rectangle and conversely. This rank is zero for the empty relation and cannot increase under multiplication on either side. It can differ from path packing. One all-ones letter on $n$ states has Boolean rank one and packing number $n$.

A relation of rank $r$ on $r$ points is Hall. Otherwise Hall's marriage theorem gives $k$ rows with fewer than $k$ neighboring columns. Cover these rows by one rectangle per neighboring column restricted to these rows, then each remaining row separately, using fewer than $r$ rectangles.

**All gaps at once.** List the $m$ letters and the empty word as $m+1$ gap indices. Start with $`w_0`$ empty. To form $`w_{i+1}`$ start with $`w_i`$ and append $`a w_i`$ for each gap $a$ in order. With $`w=w_n`$, the recurrence for the lengths is $`\ell_{i+1}=(m+2)\ell_i+m`$, so $`0<|w|\le(m+2)^n`$.

On a fixed table, if $w$ is the zero relation, every word containing it has a singleton image family and the claim is immediate. Otherwise there is a positive rank equality at $`w_i,w_{i+1}`$, possibly at $i=0$. Each $`w_i a w_i`$ is a factor of $`w_{i+1}`$. Expanding later words by their recurrence uses only these gaps. Here we identify words with their evaluations. Factor $`w_i=UV`$ through the common rank $r$. Since $`w_i a w_i=U(VaU)V`$ has rank $r$, so does $VaU$ on $r$ points. Thus $w=UPV$ for a Hall relation $P$, and $`H_a=(VaU)P`$ is Hall for every gap, including the empty one.

**Substitution.** Apply Section 5 on the gap indices, giving $`Z=z_1\cdots z_t`$ for all degrees through $n$. Only now substitute the actual gaps, allowing the empty one. Put $`e=w z_1 w\cdots z_t w`$. In the following equation the subscript of $H$ still uses indices. For every integer $`j\ge1`$,

```math
e(ae)^j=UPH_{Z(aZ)^j}V
       =UPC\sigma_Z(\sigma_a\sigma_Z)^jV.
```

At $j=M(n)$ the last power is identity, leaving $`UPC\sigma_Z V=e`$. Hence $ae$ maps $`\mathcal{F}(e)`$ into itself and this power fixes the family pointwise. This proves Theorem 3, including the length bound since $t$ is polynomial in $m,n$.

The word $e$ need not be idempotent. In the two-point check with letters the identity and a swap, $e$ also acts by the swap.

## 8. How short can these markers be?

Write $p(w),q(w)$ for the two smallest lengths among distinct first returns to $w$, counting ties. At least two exist. In $w0w$ and $w1w$, stop at the next completion of $w$ to get two different initial letters. At length $`d\le |w|`$ a return exists exactly when $d$ is a period of $w$, and must be its suffix of length $d$. In particular $`p(w)\le |w|`$.

**Theorem 4.** List all occurrences of $w$ in $W$ in order. Suppose the first returns between consecutive occurrences include two different strings. Put $p=p(w)$ and $q=q(w)$. Then

```math
|W|\ge |w|+p+q,\qquad p(W)\ge p+q,\qquad q(W)\ge 2p+q.
```

All three bounds are attained together. Thus Section 2 minimizes each marker length among chains starting at any nonempty binary marker and satisfying this condition at every step.

**Proof.** Within the span from the first start to the last end, write the occurrence starts as $`0=s_0<s_1<\cdots<s_m=S`$. Two distinct first returns give $`S\ge p+q`$, proving the length bound even if $W$ extends beyond this span.

Let $`d<2p+q`$ be the length of any return to $W$. Since $`d<|w|+S\le|W|`$, it is a period of $W$ and hence of the span. If $`d>S`$, then $`0<d-S<p`$. The overlap of the span with its translate equates the prefix and suffix of $w$ of length $`|w|-(d-S)`$. This gives the impossible smaller period $d-S$.

Thus $`d\le S`$. Translating the first occurrence by $d$ shows $`d=s_j`$ for some $`j\ge1`$. Periodicity translates the starts up to $S-d$ bijectively and in order to those from $d$ on, preserving the intervening first returns. The list of first returns has period $j$, including the trivial case $j=m$. Its first $j$ terms must already contain two distinct strings. Their lengths sum to $d$, giving $`d\ge p+q`$. Three or more terms would cost at least $2p+q$. Only $j=2$ remains. There is at most one such length, and it determines a unique string. This proves both return bounds.

Take two shortest first returns $a,b$ of lengths $p,q$. For either $c=ab$ or $c=ba$, set $W=wc$. The two successive completions use precisely those strings. Both $c,ac$ return to $W$ as in Section 2. Their lengths $p+q,2p+q$ are below $2(p+q)$, so neither can split into two or more first returns. Both lengths are at most $`|W|`$ and hence determine unique returns. Finally every initial marker has length at least one, $`p\ge1`$ and $`q\ge2`$ by uniqueness at length one. The marker $0$ attains these minima with $0,10$. Induct on the three bounds.

**Scope.** The hypothesis holds if $W$ exhibits two noncommuting returns to $w$, meaning it contains both $wa$ and $wb$ with $`ab\ne ba`$. Indeed if all consecutive returns were the same string, both $a$ and $b$ would be powers of it. Merely containing the strings $a,b$ without the marker would not suffice. The bounds leave open constructions using several different markers at a level.

## 9. Losing one path at every step

**Theorem 5.** Start at $`w_0=0`$ and append the two shortest distinct first returns in either order at each step. For each $`n\ge1`$, one table works simultaneously for every sequence of choices and every $`i\ge0`$. On it both $`\lambda(w_i)`$ and the Boolean rank of $`[w_i]`$ equal $`\max(n-i,0)`$.

**The table.** On residues modulo $n$, let $0$ send $x$ to $-x-1$ and let $1$ send $x$ to $-x$ except that it has no edge at zero. Walk on the integers from height zero. At position $j$, numbered from zero, move by $`(-1)^j`$ on a one and stay put on a zero. Write $`s_j`$ for the height after $j$ letters, $s(w)$ for the final height and $I(w)$ for the interval of visited heights.

With the missing edge restored, a start $x$ is at $`x-s_j`$ for even $j$ and $`s_j-x-1`$ for odd $j$, by induction. Each unit step therefore forbids the residue of its lower endpoint. All edges of the interval are crossed. For example, on $00100100010$ the three moving positions are $2,5,9$. The walk visits $0,1,0,-1$ in turn, forbidding starts $0$ and $-1$ modulo $n$.

The surviving starts number $`\max(n-|I(w)|,0)`$, where bars here mean interval length. They give disjoint paths by partial injectivity. Each rectangle in the resulting partial permutation covers at most one edge.

**Upper bound on the width.** By Section 8, $`a_{i+1}`$ is either $`a_i b_i`$ or $`b_i a_i`$, and $`b_{i+1}=a_i a_{i+1}`$. The lengths of $`a_i,b_i`$ are odd and even. Write $`u_i=s(a_i)`$ and $`d_i=s(b_i)`$. Concatenation gives

```math
I(xy)=I(x)\cup\left(s(x)+(-1)^{|x|} I(y)\right),\quad
u_{i+1}=u_i\pm d_i,\quad d_{i+1}=u_i-u_{i+1}.
```

Thus $`|d_i|=1`$ since $`d_0=1`$. Cover $`I(a_i)`$ by an interval of length $i$ centered at $`u_i/2`$. This works directly for $i=0,1$. For $`i\ge1`$, use $`b_i=a_{i-1}a_i`$. Inductively its second part has cover of length $i$ centered at $`u_{i-1}-u_i/2=u_i/2+d_i`$. The first fits too, being shorter by one with center shifted by half. In $`a_i b_i`$ the two centers become $`u_i/2,u_i/2-d_i`$. In $`b_i a_i`$ both are $`u_i/2+d_i`$. In each case a cover of length $i+1$ centered at $`u_{i+1}/2`$ suffices.

The addition to $`w_{i-1}`$ has cover of length $i$ centered at $`t_i=s(w_{i-1})+(-1)^i u_i/2`$ by parity. Put $`t_0=0`$. We have $`|t_1|=1/2`$ and for $`i\ge1`$,

```math
t_{i+1}-t_i=(-1)^i(u_i-u_{i+1})/2=(-1)^i d_{i+1}/2.
```

Each center moves by half a unit and the radius grows by half a unit. Thus these covers nest and the last covers the whole marker.

**Lower bound.** The factor $`w_i b_i`$ is a prefix or suffix of $`w_{i+1}`$. Its two copies of $`w_i`$ have even displacement $`|b_i|`$. Their walks are translates with final heights differing by $`\pm d_i`$, forcing width to grow by at least one. The entire factor may be translated or reflected without changing its width. Thus $`|I(w_i)|=i`$, proving the theorem.

## 10. The earlier record theorem

There is a second way to explain the width in Section 9. [R. Fokkink, W. Fokkink and J. van de Lune, 1994, Section 5](https://ir.cwi.nl/pub/1487/1487D.pdf#page=5) determined the first visits to new levels of the sum below. See also [Bruin and Fokkink, Theorem 3](https://arxiv.org/pdf/2503.11734v2#page=4). Write $`S_0=0`$. The sum $`S_k`$ and its record times $`R_i`$ satisfy

```math
S_k=\sum_{j=1}^k(-1)^{\lfloor j\sqrt{2}\rfloor},
\qquad R_0=0,\quad R_1=1,\quad R_{i+1}=2R_i+R_{i-1}+1.
```

Unit steps imply width $i$ through $`R_i`$ and width $i-1$ strictly before it for $`i\ge1`$.

**From markers to the sum.** Let $F(0)=010$, $G(0)=100$, $F(1)=G(1)=0$ and extend by concatenation. Applying $F$ or $G$ to the initial pair $(0,10)$ gives exactly the two possible first updates. All later updates commute with substitution. Thus a marker at level $i$ is $0F(z)$ or $0G(z)$, where $z$ is the marker for the remaining $i-1$ choices. The appended blocks have counts of ones starting at 1 and 2 and satisfying the homogeneous recurrence of Section 2. Their partial sums are $`R_i`$.

Always choosing $ab$ gives nested prefixes with limit $X=0F(X)$. Number its letters from one. The ones occur at $`\lfloor j(2+\sqrt{2})\rfloor`$ for $`j\ge1`$. Indeed the proposed zero positions $`\lfloor j\sqrt{2}\rfloor`$ are complementary, since the reciprocal slopes sum to one and irrationality makes the two counts through each $N$ sum to $N$. The $j$th zero produces a one in $0F(X)$ at

```math
1+3(j-1)+(\lfloor j\sqrt{2}\rfloor-j)+2=\lfloor j(2+\sqrt{2})\rfloor.
```

This verifies the equation, which determines every prefix. Returning to zero-based signs and dropping stationary steps gives $`-S_k`$ through $`R_i`$, proving the fixed-order width.

**Other orders.** Every mixed marker is a factor of $X$. For a factor $z$, the preceding zero from the leading letter or previous image gives $0F(z)$, and the next image gives $F(z)0=0G(z)$. Up to sign, any $k$ successive moves thus sum to

```math
\sum_{j=1}^k(-1)^{\lfloor j\sqrt{2}+\theta\rfloor}
```

for some phase $`\theta`$. This right-continuous step function of period two takes each value at a jump of one index $h$. At the jump its magnitude is $`|1+S_{k-h}-S_{h-1}|`$, since $`h\sqrt{2}+\theta`$ is integral there and $`\lfloor-x\rfloor=-1-\lfloor x\rfloor`$ at nonintegral $x$. For $`1\le k\le R_i`$ both indices precede $`R_i`$, so this is at most $i$. This recovers the upper bound. Equality for every marker uses the translated copies in Section 9.

## 11. Comparisons, limits and evidence

**What changed.** The [first edition](https://github.com/alext512/word-separation-notes/releases/tag/v1.1.0) used Fibonacci words and the near commutation in [Ramírez and Rubiano, Proposition 1](https://content.wolfram.com/sites/19/2014/01/Ramirez-Rubiano.pdf#page=5). Its transfer cost grew with base $`(3+\sqrt{5})/2`$. Sections 2 to 4 lower this to $`1+\sqrt{2}`$ while retaining the Hall prefix and the arbitrary-alphabet result.

**Comparison with powers.** [Demaine, Eisenstat, Shallit and Wilson, Section 6](https://arxiv.org/pdf/1103.4513#page=9) give the logarithmic NFA lower bound via periods. [Izhakian and Merlet, Section 1.4](https://arxiv.org/pdf/1806.11028#page=5) record the Boolean matrix bound $`\exp(n+o(n))`$ from powers. A law $`x^s=x^{s+t}`$ already equates $`x^{s+t}yx^s`$ and $`x^syx^{s+t}`$. The change here is in the leading coefficient.

**Hall and permutation inputs.** For the algebra in Section 4 see [Gaysin and Volkov, Proposition 4](https://arxiv.org/pdf/2009.05627v2#page=6). Section 6 uses [Xu and Regan, Lemmas 3.4 to 3.6](https://arxiv.org/pdf/2610.11098v1#page=4) with a coarse order cover. Their Theorem 1.2 suffices directly. Their [deterministic return result, Section 2](https://arxiv.org/html/2612.21244v1#S2) concerns maps. Theorem 3 covers relations and asserts only the indicated returns to the image family.

**An alternative traversal.** [Reingold, Trevisan and Vadhan, preliminary Theorem 6.2](https://omereingold.wordpress.com/wp-content/uploads/2017/06/regular.pdf#page=10) give polynomial universal vertex traversals for consistently labelled regular directed graphs. For the binary case of Section 5, lift an orbit point $p$ to $(p,b)$ with a bit $b$. Label $i$ sends it to $`(p\sigma_b,(b+i)\bmod 2)`$. Each label acts by a permutation. The lift is connected since after the first step any next bit is available. Start with bit zero. Read off the successive bits including the last. They depend only on the traversal labels and execute both outgoing choices at every orbit point. Concatenate the sequences for all possible orbit sizes. This supplies $D$ and gives another derivation of the polynomial Hall overhead.

**Limits.** Theorems 4 and 5 constrain a single chain with the stated return condition. Even the table in Section 9 loses every path on $`(01)^n`$. More generally, complete partial permutations to permutations and use the single-point version of Section 5 to visit every orbit point followed by each letter from every start. A missing edge kills all starts in that orbit during this polynomial prefix. On surviving orbits a permutation identity suffices. Arbitrary relations may retain other paths. These results leave the optimal NFA growth rate undetermined.

**Evidence and credit.** The [finite checks](https://github.com/alext512/word-separation-notes/tree/v1.3.0/checks) include a direct encoded identity on every binary table through three points. They do not prove asymptotic bounds. OpenAI Codex developed the proofs. A separate Codex session reviewed the arguments, contributed the record-time connection, tested finite cases and edited this edition. No human peer review or Lean verification of this paper has taken place. We make no priority claim. The contributor's material is released under CC0 1.0. Citation is welcome and optional.
