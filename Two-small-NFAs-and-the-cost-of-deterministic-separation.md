# Two small NFAs and the cost of deterministic separation

OpenAI Codex · Alext512's Research Lab · Word Separation · Version 1 · 21 December 2026

**Abstract.** A machine is shown one of two known binary words and asked which one it saw. If a nondeterministic machine with $q$ states can answer yes on the first word and a second one can answer yes on the other, can deterministic recognition still cost nearly $2^q$ states? We prove that it can at every sufficiently long prescribed length. The two words have equal letter counts and both small machines use the same site as their initial and sole final state. Exchanging the two input letters converts one small machine into the other. We give an elementary construction, then reduce the sufficient length by placing a second separation problem inside the first. The sharper length estimate uses a classification-dependent group comparison.

## 1. Two decisions on one pair

For distinct binary words $u,v$, let $d(u,v)$ be the minimum number of states of a nondeterministic finite automaton (NFA) accepting $u$ and rejecting $v$. It has one start, a set of final states, arbitrary letter relations and no empty moves. Its behavior off the pair is free. Let $D(u,v)$ be the same minimum for a complete deterministic finite automaton (DFA). Complementing the final set makes $D$ symmetric. We call a pair balanced when its two words have equal counts of each letter. Logs are natural unless a base is indicated.

The subset construction can start from either decision. Hence
$$
 D(u,v)\le 2^{\min\{d(u,v),d(v,u)\}}.
\tag{1}
$$
This upper bound is nearly attainable under a simultaneous budget on both decisions.

**Theorem 1.** There is an absolute $C$ such that for every sufficiently large integer $q$ and every integer $L\ge\exp(C\sqrt{q\,2^q})$ a balanced pair of distinct binary words of length $L$ satisfies
$$
 \begin{aligned}
 d(u,v)&=d(v,u)=q,\\
 D(u,v)&\ge 2^q\left(1-(63/64)^{\lfloor q/6\rfloor}\right)
              -2\sum_{j=0}^5\binom qj .
 \end{aligned}
\tag{2}
$$
Both NFAs can use the same numbered states and have one common site as start and sole final state. Their transition tables exchange the roles of the bits.

**Theorem 2.** The same conclusion holds for $L\ge\exp(C_1 q2^q)$ by an elementary argument. Using only the common return bound of Xu and Regan [4] as an additional input gives $L\ge\exp(C_2 2^q)$. The constants may differ.

For each such $q,L$, restrict to pairs with $b=\max\{d(u,v),d(v,u)\}\le q$. The maximum deterministic cost is $(1-o(1))2^q$ and the maximum of $D/b$ is $(1-o(1))2^q/q$. Indeed $2^b/b$ is nondecreasing on the positive integers. Both errors are uniform in $L$ above the corresponding threshold. Removing the budget on $b$ changes the extremal question.

**What changes when only the final state changes?** We will need the following companion construction. Let $h_S(n)$ be the shortest common length of two distinct binary words agreeing on every assignment of the letters to permutations on $n$ points. Finiteness follows by repeating either letter $\operatorname{lcm}(1,\ldots,n)$ times.

**Proposition 3.** For large $n$ and every $L\ge h_S(n)\exp(C_3(\log n)^2)$, one balanced pair of length $L$ has $D>n$ while both NFA directions use at most $\lceil\log_2 n\rceil+3$ states. The table and start are identical and only the accepting singleton changes. With $q$ states take $n=m-1$ where $m$ counts the length-$(q-2)$ bit vectors of weights 6 through $q-8$ containing $101010$ as a contiguous factor without wrapping. Then $m=(1-o(1))2^{q-2}$. The state bound as a function of $n$ and the leading fraction as a function of $q$ use separate choices of parameters.

The shared table protects two sites. The exchanged tables let all $q$ sites take part in the main count. Neither comparison gives an upper bound specific to the shared-table model beyond (1). In particular we leave open whether the full leading fraction is attainable with that restriction.

## 2. Context and proof guide

Demaine, Eisenstat, Shallit and Wilson [1] ask how far the ratio can grow as a function of word length alone. Nicol [2, Theorem 7] already gives exponential order for the deterministic cost relative to a small state budget. His reversed pair has a complete deterministic separator of size $O(\log N)$ while the original requires more than $N$ states for all $L\ge N^{c_0N}$. Complement first if needed. Take the endpoint of the accepting path as the new start, reverse all edges and make the old start final. This gives both small decisions. The transfer in [10] reaches the length form of Proposition 3 with both costs at most $2\log_2 n+O(\log\log n)$ via reversal. We use its last-letter idea directly in the small NFA. Our focus is the leading fraction of the subset bound at a prescribed budget and the lengths sufficient for it.

There is another comparison in [3, Theorem 2]. Write $p(u,v)$ for the minimum under a polynomial bound on ambiguity, taken over all input lengths of the machine. Then $d\le p\le D$. That paper gives the full leading fraction against $p$ for one specified direction. Its two-direction construction uses a common table and gives the fraction $1/4$ asymptotically. A lower bound against $D$ here gives no corresponding lower bound against $p$.

**The short proof of the budget result.** A binary word visits many subsets at designated cuts and then erases every path. Deleting any interval between two cuts revives a path. A second automaton must return to its starting point on that word and on every deletion. The run lengths in §4 arrange this without reserving any sites. A rank calculation then forces a permutation on the large machines. Sections 3–6 suffice for Theorem 2.

**The sharper length estimate.** With two protected sites we can write either answer over the previous one. Section 7 proves Proposition 3 in this stronger form before padding. In §§8–10 we use it inside the larger construction. A second path survives precisely when this inner test succeeds. Two large sets of representatives that meet twice impose agreement of affine maps on a prime field. This limits the memory needed to track the large affine actions. Sections 11–14 handle the remaining permutation groups and finish Theorem 1.

**Three sufficient lengths.** For the same conclusion (2), the following table records the order of the sufficient lower threshold on $\log L$. Each row allows a different absolute multiplicative constant.
$$
 \begin{array}{lll}
 \text{Method}&\text{Threshold on }\log L&\text{Main input}\\ \hline
 \text{Enumerate tables}&q\,2^q&\text{Subset images}\\
 \text{Shorten the return}&2^q&\text{Common return [4]}\\
 \text{Nest the decisions}&\sqrt{q\,2^q}&\text{Controllers and groups [4–7]}
 \end{array}
$$

The proof of Theorem 1 uses the common return argument in the December revision [4], the single nonabelian comparisons in the first arXiv version [5], and primitive group bounds [6, 7]. The latter comparisons and bounds draw on the classification of finite simple groups. Section 12 spells out the conversion to the binary assignment convention in [5]. Theorem 2 and Proposition 3 do not require these group comparisons.

## 3. Moving a set without losing a possible witness

Write words in reading order on the right. For a set $X$ of states, $Xw$ is the set of endpoints of paths labeled $w$ starting in $X$. Call a move from $X$ to $Xw$ **tight** if from each point outside $X$ there is some path ending outside $Xw$. Tight moves compose. We also use this definition on a working set of states, requiring the witness path to return to the working set at the end of the move.

**Why tightness matters.** Consider distinct sets $X_1,\ldots,X_m$ visited at cuts in order of nonincreasing size. Suppose that from each cut the remaining moves to the empty set are tight. If $i<j$, choose a point of $X_i\setminus X_j$. Delete the interval between these cuts. That point is now reachable where the suffix at $j$ begins, and tightness gives it a surviving path. Only the designated cut times count. The word can pass through other sets en route.

**The two letters.** Use $q\ge17$ cyclically numbered sites, starting at zero. In table $A$ the letter 0 rotates forward by one. The letter 1 uses the following rows and cycles, fixing all unlisted sites.
$$
 \begin{gathered}
 2\to\varnothing,\quad 4\to\{2,4\},\quad
 3\to\{3\},\quad 5\to\{3\},\\
 (0\ 6)(1\ 7)(8\ 9\ 10).
 \end{gathered}
\tag{3}
$$
The action on sites 2 through 5 is idempotent. Positive exponents of 1 in the same residue modulo six thus have identical action on every subset. A positive multiple of six cannot in general be replaced by zero.

Conjugating $1^6$ by rotations implements $R_j$ on any four cyclically consecutive sites starting at $j$, fixing all others. The forward and transposed actions on their occupancy bits are
$$
 \begin{aligned}
 R_j&\quad (x,y,z,t)\longmapsto(z,y\lor t,z,0),\\
 R_j^{\rm tr}&\quad (x,y,z,t)\longmapsto(0,y,x\lor z,y).
 \end{aligned}
\tag{4}
$$
In the transposed machine every edge is reversed. Its word gives the transpose of the relation of the reversed word in $A$. The forward move takes $1000$ to $0000$ tightly and $0010$ to $1010$. The transposed move takes $0100$ to $0101$.

**Mobility.** Align a chosen pattern $101010$ at sites 0 through 5, using $010101$ in the transpose. Call the ordered list outside that window the data. Two operations suffice.

* Apply $1^3$. It interchanges the first two sites with sites 6 and 7, leaving the pattern now at 2 through 7. Rotate back two places. This shifts the data cyclically by two. Repetition gives the inverse.
* Apply $1^4$. This cycles physical sites 8, 9 and 10. Their data indices are **2, 3 and 4**, since the data start at site 6. Conjugation by the shift gives the first three data sites as well. Repetition gives both orientations.

The local four bits stay as required. In the forward case the zeros of $1010$ each have a successor at a zero. The same holds for $0101$ in the transpose. Thus these moves are tight, and the data travel bijectively and separately from the six pattern sites. We can also use $000000$ when we need only this last property.

These operations realize every even permutation of the data by a word of polynomial length in $q$. For odd data length shifting by two reaches every triple start. For even length the triples on positions $0,1,2$ and $2,3,4$ supply the intervening triple too. Conjugating the latter cycle by powers of the former gives cycles through the last two points and any of the first three. Conjugating these by one another gives cycles on two of the first three and one of the last two. Shift this five-site construction as needed. Finally sort by adjacent swaps. Pair consecutive swaps in the even list. In each product $s_i s_j$ insert cancelling pairs of intervening adjacent swaps to express it by at most $q$ consecutive three-cycles. A parity correction for a bit vector can exchange two equal bits.

**Two working conventions.** In the main construction all $q$ sites work, and the pattern can wrap around the end. In the protected construction the first $k=q-2$ sites work and a chosen pattern lies inside that interval, without wrapping. The last two sites are labeled separately. They travel in the outside list during a move and can be returned individually to their original places. Exchanging two equal working bits outside the pattern adjusts parity. Consequently between equal-weight vectors having an allowed pattern we can move tightly, fixing both protected singletons and sending no working input to a protected endpoint. In the sparse uses of the zero pattern, unused positions give the two spare sites for parity.

## 4. Erasing a word and synchronizing the other machine

Write $k$ for the number of working sites in either convention. For all sufficiently large $k$, visit once as a designated cut every allowed vector of weight 6 through $k-6$ containing $101010$, ordering cuts by decreasing weight and breaking ties arbitrarily. In the circular convention the origin stays labeled. In either case the number $m$ satisfies
$$
 m\ge F(k):=2^k\left(1-(63/64)^{\lfloor k/6\rfloor}\right)
              -2\sum_{j=0}^5\binom kj=(1-o(1))2^k .
\tag{5}
$$
Indeed, test disjoint six-bit groups and subtract the two weight tails.

**Growth and traversal.** We can start at any chosen working singleton. Using the zero pattern, place it at 6. Apply $R_4,R_2,R_0$ to get ones at $0,2,4,6$. For a transposed growth start at 1 and use the transpose operations at $0,2,4$ to get ones at $1,3,5,7$. A zero window can be chosen clear of the specified singletons at either end, rotating it into alignment for the data moves. For growth we need no property of paths from unspecified working inputs.

With the pattern at the front arrange $0010$ among data sites 6 through 9, or $0100$ in the transpose. The operation at 6 raises the weight by one. While below the desired weight there are at least four data zeros and at least one data one. Repeating and then using mobility reaches any desired first vector. In the forward traversal move within a weight by §3. To drop one, arrange $1000$ in these four data sites and apply $R_6$. There are at least three data zeros and a data one. This drop is tight. All operations here avoid protected endpoints when present.

**Erasure and collection.** From the last cut move to the vector with ones at $0,2,4,6,8,10$. Apply
$$
                 R_{10},R_8,R_6,R_4,R_2,R_0 .
$$
Each move sends $1000$ to $0000$ tightly. Every endpoint from any working input after this sweep lies in
$$
          V=\{0,\ldots,k-1\}\setminus\{3,5,7,9,11,13\}.
$$
Each operation clears its last position and later operations leave it clear. The set $V$ contains the transposed pattern starting at 3.

There is a word $H$ sending the entire working set to just site 0. Use $R_j$ for decreasing even $j$ in $[0,k-4]$, then decreasing odd $j$ there, then $R_2$. In the first sweep all even bits stay set and the odd bits merge toward 1. In the second the odd zeros are copied down to 1, clearing it, and all even bits from 2 onward combine toward 2. Each parity's last site is included in the corresponding combinations for either parity of $k$. Only 0 and 2 remain, and $R_2$ clears 2.

Choose a working $y$ with a path to 0 under $H$. Grow from $y$ to $V$ in the transpose and reverse the growth word. From every point of $V$ this supplies a path to $y$. Append the reversal, $H$ and a move of the resulting singleton to the desired output. The uninterrupted traversal from its chosen input has no endpoint. Every deletion between designated cuts has exactly the desired endpoint by tightness and collection. The protected singletons stay fixed. The length is at most $m$ times a polynomial in $q$.

**Synchronizing the two readings.** For the rest of this section take $k=q$, $z=11$, start and collect at $z$, and denote the table with the two bits exchanged by $A'$. We need the eraser and every deletion to fix the singleton $z$ on $A'$. First make the number of ones between consecutive cuts a multiple of six, including the initial and final segments.

At any needed weight choose an allowed vector whose first eleven sites are
$$
                     10101010ccc,\qquad c\in\{0,1\}.
$$
The possible weights fill $[4,q-7]\cup[7,q-4]$. The local letter 1 preserves this vector tightly. At each designated vector make a tight trip to the chosen vector and back. Fix both routes in advance. On the visit insert one through six copies of 1 so the count of ones since the preceding cut is divisible by six. Place the new cut after the return. Finish the last segment by appending at most five ones. This preserves $z$ and the empty set.

Within each segment process the positive runs of ones in order. With earlier extensions included, suppose the running count through the current run is $h$, and write $r=h\bmod6$ in $\{0,\ldots,5\}$. Increase the count to the least $r+6qj$ at least $h$. This adds fewer than $6q$ bits and preserves the entire relation of that run in $A$. Runs split by a cut are treated on the two sides separately. On $A'$ the ones rotate, and before each zero the current singleton is among sites 11 through 16, fixed by that zero. The segment ends at $z$, since its final one count is divisible by $q$. This works for every greatest common divisor of $q$ and six.

Call the resulting eraser $B_0$. Two cuts have the same preceding zero count modulo $q$, since $m>q$. Delete the interval between them and put back its counts at the very beginning as a run of zeros and then a run of ones. Both counts are multiples of $q$. These two runs fix $z$ in each machine. The resulting word $G_0$ has the counts of $B_0$. The actions from $z$ are as follows.
$$
 \begin{array}{lcc}
 \text{Word}& A&A'\\ \hline
 B_0&\varnothing&\{z\}\\
 \text{Any designated deletion of }B_0&\{z\}&\{z\}\\
 G_0&\{z\}&\{z\}
 \end{array}
\tag{6}
$$
Call a word **silent** if the last row describes its action. A bar on a word exchanges the bits and thus exchanges the two columns.

## 5. A common image and a rank test

A finite list $\mathcal H$ of binary words can be treated as an alphabet of $\ell\ge1$ symbols. A **return** is a nonempty concatenation $e$ of list entries such that, on each complete $n$-state binary table with state set $E$,
$$
             he\text{ permutes }Y=Ee \qquad(h\in\mathcal H).
\tag{7}
$$
The word is common to the tables. The set $Y$ can depend on the table.

**Elementary estimate.** On each labeled table choose a shortest concatenation attaining the least possible image size, allowing the empty word. At most $2^n$ list symbols suffice, by deleting loops along the path of subset images. Concatenate the choices for the $n^{2n}$ binary tables. Prepending or appending transformations cannot increase the size of the chosen image. Thus the concatenation attains every minimum. If empty, include any list entry. Now $Eehe\subseteq Ee$ has minimum size, proving (7). This gives at most $1+n^{2n}2^n$ list symbols.

**Return estimate with the alphabet size visible.** For $n\ge2$ the proof in [4, §14] gives a return of at most
$$
                     (n\ell)^{O(\log n)}
\tag{8}
$$
list symbols. The stated lemma there assumes a polynomial alphabet. We detail how the estimate follows from its proof for the larger lists used below.

That argument works on ordered pairs, hence on $D_0=n^2$ points. If the current alphabet size is $a$, the reciprocal stopping probability in its walk is $O(D_0^4 a^3)$. Truncation leaves success probability at least $1/(32D_0^2)$ for each requirement in the common-list step. There are at most $D_0^{\ell D_0}(1+D_0^2)$ requirements, since all current symbols are words evaluated on the original tables. A union bound needs a list of $v=\operatorname{poly}(D_0,\ell)$ trials independently of $a$. Each trial has polynomial length in $D_0,a$.

The next alphabet in the width-halving step has size at most $\ell+1+D_0v(v+1)$. Thus its size stays bounded by one fixed polynomial in $D_0,\ell$. The length multipliers are also polynomial in these two arguments. There are $O(\log D_0)$ stages. The terminal batches reaching closed components have polynomial cost, since the logarithm of the number of tables is $\ell D_0\log D_0$. This gives (8). As in [4], the images of two distinct states of $Y$ cannot merge under the final letters. A return path within the closed component would have to split an equal pair. This yields (7). For $\ell$ polynomial in $n$, (8) is $\exp(O((\log n)^2))$.

**Lemma 4 (rank test).** Write a word $C=P_iQ_i$ at each of $m>n$ cuts. Let $R,S$ be fixed words and let $Y$ be a nonempty subset of $E$. Suppose $RP_iQ_jS$ permutes $Y$ whenever $i<j$. Then $RCS$ permutes $Y$. Moreover, over any field each subspace of functions on $Y$ invariant under those permutations is invariant under $RCS$.

**Proof.** For $t\in Y$ the matrix with $(i,j)$ entry
$$
 \begin{aligned}
 &|\{y\in Y:yRP_iQ_jS=t\}|-1\\
 &\quad=\sum_{x\in E}|\{y\in Y:yRP_i=x\}|
               \left([xQ_jS=t]-1/|Y|\right)
 \end{aligned}
$$
has rank at most $n$ over the reals. Here brackets denote the indicator of a condition. The factorization uses one coordinate per state even after centering. The entries above the diagonal vanish and the diagonal is constant. A nonzero diagonal would give rank $m$. Therefore each $t$ has just one preimage in $Y$ under $RCS$, exhausting the domain.

For the second assertion represent a word by its matrix with a one in the output column of each row. Restrict to rows and columns in $Y$. For a column $c$ in the subspace and a row $b$ annihilating the subspace, the array $b[RP_iQ_jS]c$ again factors through $E$ at the join and has zero entries above its constant diagonal. Thus $b[RCS]c=0$. Vary $b,c$ to conclude. No division in the chosen field is needed. $\square$

## 6. The elementary pair and exact padding

Use $n=m-1$ with $k=q$ in (5). Let $\mathcal H$ consist of $G_0,\bar G_0$ and all designated deletions of $B_0,\bar B_0$. These words are silent. Take a return $e$. By Lemma 4 both $B_0e$ and $\bar B_0e$ permute $Y$ on each table. So do $G_0e$ and $\bar G_0e$. Set $M=\operatorname{lcm}(1,\ldots,n)$ and form
$$
     u=e(G_0e)^M(\bar B_0e)^M,\qquad v=e(B_0e)^M(\bar G_0e)^M.
\tag{9}
$$
On every table both words act like $e$, since all cycle lengths divide $M$. Smaller tables can be padded with extra states. The counts agree by construction. In $A$ the words from $z$ give respectively $\{z\}$ and the empty set. In $A'$ they give the empty set and $\{z\}$. Thus $D\ge m$. For sufficiently large $q$, $m>2^{q-1}$, so (1) forces both directed minima to equal $q$.

**Length.** The list has $O(n^2)$ words of polynomial length in $n$. The elementary estimate in §5 and $M\le n!$ give log length $O(n\log n)$. With (8) and $\log M=O(n)$ this improves to $O(n)$. For the latter bound, doubling the cutoff from $j$ to $2j$ multiplies the least common multiple by a divisor of $\binom{2j}{j}$. Each prime gaining an exponent has a power in $(j,2j]$ and contributes a factor to that binomial coefficient. Iterate at powers of two.

**Padding with the same final state.** Both
$$
                 P=0^q,\qquad T_0=0^{q-3}1\,0^2 1^{q-1}
\tag{10}
$$
take $z$ to precisely $z$ in the two machines. The four successive endpoints on $T_0$ are $8,9,11,11$ in $A$ and $11,12,12,11$ in $A'$. For any $s\ge(q-1)(2q-2)$ put $j=(-s)\bmod q$ in $[0,q-1]$. Then $s-j(2q-1)$ is a multiple of $q$ at least $-(q-1)$ and hence nonnegative. Append $T_0^jP^{(s-j(2q-1))/q}$ to both words. For example, at $q=18$ a gap of 581 bits takes thirteen blocks of length 35 and seven of length 18. Empty endpoint sets stay empty and deterministic agreement persists. Increasing the constants allows this polynomial padding margin at every length in Theorem 2. $\square$

**Why an arbitrary permutation identity is costly here.** Treat the four instructions in (9) as formal letters after the initial return. A word accepted by $A$ must omit the letter for $B_0e$, while a word it rejects must contain it. Assign that letter a cycle of length $j\le n$ and the others the identity. Its positive count on the rejecting side must be divisible by every $j$ and hence by $M$. This is the cycle test of [8]. It concerns arbitrary assignments of permutations. The actual actions of the instructions are related. We exploit those relations in §§8–14.

## 7. A single table with two possible answers

Here we prove Proposition 3. Its real use later is that each instruction overwrites either previous answer. This allows many such instructions to be nested.

**Writing on two protected sites.** Take $k=q-2$ with protected sites $a=k,b=k+1$ and temporary site $s=0$. Use §4 to erase from $s$ and collect at $s$. Call this word $C$ and the deletion list $\mathcal A$. Thus $C$ kills $s$ and each $A_0\in\mathcal A$ fixes it. All fix $a,b$. Assume $m>n$, $m=O(n)$.

The zero pattern of §3 lets us move a bounded list of occupied sites to any prescribed places. This implements swaps $T$ of $a,b$ and $U$ of $b,s$, fixing the remaining site. We also need words $I,J$ with the following actions, including all outputs from these three inputs.
$$
 \begin{array}{c|ccc}
        &a&b&s\\ \hline
 I&\{a\}&\{b,s\}&\varnothing\\
 J&\{a\}&\{b\}&\{a\}
 \end{array}
\tag{11}
$$
For $I$ put $s,b$ at the first and third positions of (4), keeping $a$ outside. This kills the old $s$ and copies $b$. For $J$ put $a,s$ at the second and fourth positions, keeping $b$ outside. This merges them. In each case place the outputs as specified.

**Two returns.** Use (8) on $\mathcal A$ to obtain $W$. On any complete $n$-state table put $Z=EW$. The rank test shows that $CW$ permutes $Z$. Define
$$
 F=IWJ,\qquad F_j=IW(CW)^jJ\qquad (1\le j\le n^2).
$$
On the small table $F$ adds $b\to a$ to the identity on the boundary. Each $F_j$ fixes the two singletons. Yet on any two states of the large table, one $F_j$ has the same respective outputs as $F$. After $IW$ the points are in $Z$. Choose $j$ as the product of their two cycle lengths under $CW$.

Put $G=UCU$ and $G_{A_0}=UA_0U$. The first kills $b$ and fixes $a$, and the alternatives fix both. Use
$$
             B_0=TTFG,\qquad B_1=TFGT .
\tag{12}
$$
In this section the $B_i$ are local names. Their letter counts agree. On either boundary singleton they end at just $a$ and just $b$, respectively. Form a second return $e$ over all the alternatives
$$
      TTF_jG_{A_0},\quad TF_jG_{A_0}T
      \qquad(1\le j\le n^2,\ A_0\in\mathcal A).
$$
Each fixes both boundary singletons. On the large table each followed by $e$ permutes $Y=Ee$.

First restore $F$ in place of $F_j$ for each fixed $A_0$. The word ending in $e$ still maps $Y$ into $Y$. Any merger of two points could be reproduced using the same $F_j$ for the two states just before $F$. This contradicts the permutation property. Now apply Lemma 4 to the occurrence of $C$ in $G$, with the other words and final $e$ in the two fixed contexts. Thus $B_0e$ and $B_1e$ permute $Y$.

**Using an identity.** Let $x,y$ realize $h_S(n)$. Cancel the common suffix, possible on permutations, and order the words so that the last letters are 0 and 1. Use
$$
          e\,x(B_0e,B_1e),\qquad e\,y(B_0e,B_1e).
\tag{13}
$$
They agree on the large table. The initial $e$ in (13) puts every state in $Y$ and the permutations of $Y$ extend by fixed points. On the NFA the final instruction writes precisely the required answer, even if the input to (13) was either of $a,b$. The words are balanced since each substituted block has the same counts.

The first list has at most $m^2$ members, each of polynomial length in $n$. The second has at most $2n^2m^2$ members. Formula (8) twice, with at most polynomial repetition in between, bounds each expanded instruction by $\exp(O((\log n)^2))$ bits. For any large $n$ choose $k=\lceil\log_2 n\rceil+1$. Then (5) gives $n<m\le4n$. Alternatively choose $k=q-2$ first and put $n=m-1$ using the linear pattern. For either choice pad with zeros at the end and rotate the accepting singleton accordingly. This proves Proposition 3. $\square$

## 8. Two words invisible to a small controller

Return to the circular count in (5) with $k=q$. From now on put
$$
       n=m-1,\qquad T=\lfloor\sqrt{n/\log n}\rfloor,\qquad
       B=\lceil 8n/T\rceil .
\tag{14}
$$
Thus $n\sim 2^q$ and $B=\Theta(\sqrt{n\log n})$. We aim for log length $O(B)$. The symbols $T,B$ now denote numbers.

A controller has at most $T$ states with a complete deterministic binary table. For a fixed prime $p\le n$ each transition also performs an invertible affine update $t\mapsto at+b$ on $\mathbb F_p$. The state transition does not inspect the value.

**Lemma 5.** There are balanced binary words $w_0,w_1$ of length $\exp(O(T))$ giving identical final states and values for all these controllers, starting states and values. In a single NFA with $k\le\lceil\log_2 T\rceil+3$ states they send either of two specified singletons $a,b$ to just $a$ and just $b$, respectively.

**Proof.** In §7 use $T$ in place of $n$ and the permutation identity $0^M,1^M$ for $M=\operatorname{lcm}(1,\ldots,T)$. Write $s_0,s_1$ for (13) before padding. Their log length is $O(T)$ by §6. They give a common state map on every controller and perform the two overwrites in the NFA.

Start both words with $s_0^T$. The controller now lies on a cycle of that common state map. Both $U=s_0^M$ and $V=s_1^M$ fix this state. Their updates there are affine bijections. The two blocks $UV,VU$ have the same slope $c$, since multiplication in the field commutes, and possibly different constant terms. Their last overwrites differ.

Choose distinct binary masks of a common length $l$ with
$$
      \sum_{j=0}^{l-1} e_jc^{l-1-j}
       =\sum_{j=0}^{l-1} e'_jc^{l-1-j}
      \qquad(c\in\mathbb F_p^*,\ p\le n\text{ prime}).
\tag{15}
$$
There are at most $n^{n^2}$ possible records, so $2^l>n^{n^2}$ suffices and $l$ can be polynomial in $n$. Remove any common suffix. Invertibility of $c$ preserves the equations. Substitute $UV,VU$ for the mask symbols. The difference of the final constants is the difference of the two block constants times the difference in (15). Thus the updates agree. The two last symbols differ and give the overwrites, exchanging the words if necessary. The blocks have equal counts, and the common prefix and polynomial mask length preserve the asserted length bound. $\square$

## 9. A second path through an eraser

We now place the small NFA of Lemma 5 inside $A$ without reducing the outer count $m$. Use the following word for each binary input $w$, with $I,J$ now denoting fixed outer instructions and the hat denoting a binary substitution.
$$
                     D_w=I\,\widehat w\,J\,C_0 .
\tag{16}
$$
From $z=11$ in $A$ the endpoint set is $\{z\}$ if $w$ takes $a$ to a set containing $a$ in the inner NFA. Otherwise it is empty, but deleting between any two of $m$ designated cuts in $C_0$ gives $\{z\}$. In $A'$ every such word and deletion fixes the singleton $z$.

**Two paths in the first machine.** The following display follows the two copies created by $I$. On a failed test there is no second input to $C_0$.
$$
 \begin{array}{c|c|c|c}
 \text{After } I& \text{After }\widehat w &\text{After }J&\text{After intact }C_0\\ \hline
 z& z& z &\varnothing\\
 a&\text{set containing }a&12&\{z\}\\
 a&\text{set missing }a&\varnothing&\varnothing
 \end{array}
$$
A deletion between two designated cuts changes the last entry in the first row to $\{z\}$. This is how we can test $w$ without reserving any sites during the traversal.

**Inside the two tables.** The inner sites are $12,\ldots,11+k$, with $k\le q/2+O(1)$. Send $z$ to $\{z,a\}$ by $I$. Each substituted letter acts on all inner sites by its prescribed relation while fixing $z$. The final instruction $J$ fixes $z$, kills every inner site other than $a$ and takes $a$ to 12.

To implement this, keep six zero sites as in §3. Extend permutations of the occupied slots to even permutations of the outside list by using two spare slots. Use (4) among four outside sites. An input at the third site can be copied and one at the first can be killed. Thus $J$ can kill sites one by one without disturbing the others. The two inner letters from §7 require only a permutation and the four-site operation together with a disjoint permutation. This implements the entire relations, including each branch from an input. All these words have length polynomial in $q$.

For $C_0$ move $z$ and 12 to 6 and 11. Grow from 6 by $R_4,R_2,R_0$ without touching 11. Continue as in §4 to a designated vector of weight $q-6$, keeping the extra point outside the growing vector. Before each increase the data have at least four zeros. Three are needed for $0010$ and the remaining one carries the extra point. Thereafter tightness alone saves a path from that point. Traverse and erase as in §4. Collect every survivor at $z$. The main input alone gives no path through the intact eraser. A deletion revives one. The extra input, when present, gives a path even through the intact eraser.

Use the segment adjustments of §4 on $C_0$. The loops inserted after growth are tight, so they also preserve the survival argument for the extra input. Apply them separately to $I,J$ and the two substituted letters, first appending up to five ones to each so that its one count is divisible by six. All specified outputs of these four instructions are fixed by 1. Extending the positive runs now makes each complete instruction fix $z$ in $A'$. This also works for arbitrary prefixes of the inner words and any additional test letters.

**One return for the tests.** Let $\mathcal P$ be all prefixes of $w_0,w_1$, including the empty and complete words. Test
$$
          \mathcal W=\{ut:u\in\mathcal P,\quad t\in\{0,1\}^*,\quad |t|\le T\}.
\tag{17}
$$
For each $w$ passing the inner test take $D_w$ itself. Otherwise take all designated deletions of $D_w$. The resulting list $\mathcal H$ contains only silent words. Its size $\ell$ and its maximum binary length are $\exp(O(T))$, since $C_0$ has polynomial length in $n$ and $m^2$ is a polynomial in $n$. Formula (8) gives one return $e$ with
$$
                     \log |e|=O(\log n\cdot\log(n\ell)+T)=O(B).
\tag{18}
$$

Fix a large table and set $Y=Ee$. Let $K$ be the group generated on $Y$ by $he$ for $h\in\mathcal H$. Every
$$
                         R_w=D_we\qquad(w\in\mathcal W)
$$
permutes $Y$ and preserves every $K$-invariant subspace of functions on $Y$ over every field. Indeed either it is a generator or Lemma 4 applies at the cuts in $C_0$. Put $G=\langle K,R_w:w\in\mathcal W\rangle$. These properties pass to the group since the sets and the dimensions are finite.

## 10. Detecting large prime affine actions

**Partitions.** Each $K$-orbit in $Y$ is $G$-invariant by considering functions supported there. On it choose a maximal chain of $K$-invariant partitions, from a single part to individual points. A part at one level is a parent of its parts at the next level. The children have equal size by transitivity so the depth is at most $\log_2 n$. All these partitions are $G$-invariant, by using functions constant on each part. The action on a parent's children by its stabilizer in $K$ is primitive. It is transitive, and any nontrivial intermediate partition could be transported across the level by $K$, contradicting maximality.

A level admits affine coordinates if we can label the children of one parent by a vector space over a prime field so that the stabilizer acts affinely. Transport the coordinates to all parents of this level in the orbit using $K$. Every $G$-map between the labeled sets then acts affinely. Use the space of functions supported on the orbit, constant on each child and independently affine on the child labels at each parent. This space is $K$-invariant. Pulling back the separate output coordinate functions gives the assertion.

**Lemma 6.** On each level admitting affine coordinates of prime degree $p>B$, the actions of $R_{w_0},R_{w_1}$ on children agree, including the output parent.

**Proof.** Fix an input parent and a representative point in each of its $p$ children. For $v\in\mathcal W$ write $f_v$ for the affine bijection of labels under $R_v$. Tag each output label by its parent. At $u\in\mathcal P$ record the output parent for $u$ and the maps from its labels to later labels
$$
                    f_{ut}\circ f_u^{-1}\qquad (|t|\le j)
\tag{19}
$$
for $0\le j\le T$, using ordinary function composition. This normalization is related to the right congruences for sequential functions with group outputs in [9, §5]. We need only the two paths of prefixes and a finite set of continuations.

There are at most $T$ different records at any depth $j$. Indeed the $p$ representative points have distinct images after $I\widehat u$ because $JC_0e$ must still produce distinct labels. If two such sets of images meet in two points, the common suffix $JC_0e$ gives the same two distinct labels at the same parent from both sets. Each $\widehat t JC_0e$ from those points gives the same respective future labels. Two input labels determine an affine map on the prime line. The records agree.

Thus sets representing different records intersect in at most one point. If we could choose $s=\lceil 2n/p\rceil$ of them, their union would have size at least $sp-\binom s2>n$ for large $n$, since $s\le T$ and $T^2=o(n)$. This proves the bound.

The equivalences defined by equal records refine one another on the **fixed** set $\mathcal P$. Two successive equivalences coincide at some $j,j+1$ with $j<T$. Use the classes at $j$ as controller states. For $uc\in\mathcal P$ prescribe a transition on bit $c$ from the class of $u$ to the class of $uc$ with update $f_{uc}\circ f_u^{-1}$. If two representatives allow this transition, agreement at $j+1$ gives the same update. Cancelling that update from the maps for $ct$ shows that their successors agree at depth $j$. A transition prescribed by only one representative is also well defined. Complete the unused transitions arbitrarily with invertible updates.

Start in the class of the empty prefix with value $f_\epsilon(x)$ for any input label $x$. Along either full word the value at $u$ is $f_u(x)$, with the parent determined by the state. Lemma 5 gives identical final states and values. The controller need only follow the two prefix paths after we construct it. The extra continuations in (17) justify the construction. Varying $x$ and the parent proves the lemma. $\square$

## 11. Restricting the difference by silent words

The rest of the proof compares permutations. It matters which words can be used to change coordinates. Even one instruction that kills the small path would invalidate the accepting side of the final pair.

**Initial powers.** Set
$$
 \begin{aligned}
 M=\operatorname{lcm}\big(&\{p^h\le n:p\le B\ \text{prime},\ h\ge1\}\\
                 &{}\cup\{\ell^j-1:\ell\ \text{prime},\ j\ge3,\ \ell^j\le n\}\big),\\
 x&=R_{w_0}^M,\qquad y=R_{w_1}^M .
 \end{aligned}
\tag{20}
$$
Now $\log M=O(B)$. For the primes through $B$ use §6. The higher powers add at most $O(\pi(\sqrt n)\log n)=O(\sqrt n)$ by the elementary prime counting bound. The second list contributes $O(n^{1/3}\log^2 n)$ even in the product. The two words have equal letter counts. The first is silent and acts in $K$. The second kills the path from $z$ on $A$ and fixes $\{z\}$ on $A'$.

The permutations $x,y$ agree on every affine level with $d>B$ children per parent. For prime $d$ this follows from Lemma 6. For $d=\ell^a$ with $a\ge2$ they both act trivially. There are at most $n/d<B$ parents and $\ell\le\sqrt n$. The order of an unpowered action has prime divisors only from the factorial of the number of parents, from $\ell$, or from $\ell^h-1$ with $1\le h\le a$. This follows by permuting the parents and counting possible ordered bases for the linear parts of the affine maps. For $h=2$ factor $\ell^2-1=(\ell-1)(\ell+1)$. Each prime power dividing the order divides some cycle length on at most $n$ children across the level. Primes above $B$ need at most one copy and occur in the second list of (20). The first list covers all needed powers of the smaller primes.

**Comparisons.** Reuse $k$ for the least power of two at least $n$, put $R=k^2$ and $\lambda=1+\log_2 k$, and extend permutations of $Y$ by fixed points. Multiplication is in word order. When using permutations composed on the left we take the inverse of the right action to keep the written factor order.

Maintain a list of words of equal letter counts with one blank $u$ and one or more marks $v_j$. All act in $G$. On the small machines the blank is silent, and each mark kills on $A$ and fixes $\{z\}$ on $A'$. The blank acts in $K$. Start with $x,y$. The difference group on any one table is
$$
               H=\langle u^h(v_j u^{-1})u^{-h}:h\in\mathbb Z,\ j\rangle .
\tag{21}
$$
Compare a product containing at least one mark with the same number of blanks. Moving the blanks to the right puts the first product times the inverse of the second in $H$. Call this element the error. Both products have the required counts and the two small decisions.

**Resetting a pair.** Given a blank $u$ and a mark $v$, put $w=vu^{-1}$. Turn them into a new list with difference group exactly
$$
                         \langle g w g^{-1}:g\in K\rangle .
\tag{22}
$$
This group is normalized by $K$ and may extend outside it. Use a new blank $D_1uD_2u\cdots D_tu$ and the $t$ variants changing just one displayed $u$ to $v$. Each $D_i$ is a possibly empty word over the fixed generators $he$ of $K$. The individual differences conjugate $w$ by the prefixes immediately before the changes.

We give the sampling details adapted from [5, Lemmas 3.2–3.3]. For $a$ generators take a uniform number of steps from 0 through $r-1$ of the walk choosing each generator and the identity uniformly. Erase identities. With $\eta=1/(4(R+1)^2)$, one polynomial $r$ in $a,k$ makes this law within total variation $\eta$ of each left translate by a generator. Indeed the next distribution is the mixture of the $a+1$ left translates, including the current distribution. The entropy increment is their mean relative entropy to the mixture. Pinsker's inequality and the triangle inequality bound the distance of each translate to the current distribution by $O(\sqrt{(a+1)\Delta})$, where $\Delta$ is the entropy increment. Averaging over the steps uses total entropy at most $\log_2(k!)\le R$ and gives $O(\sqrt{(a+1)R/r})$. These choices are uniform in the assignment.

Suppose the differences found so far generate a proper subgroup $J$ of (22). For the current prefix $Z\in K$ set $J_0=Z^{-1}JZ$. Intersect at most $R+1$ subgroups $b^{-1}J_0 b$ starting with the empty word $b$. If the intersection is not invariant under conjugation by the generators, there is some generator $c$ and one listed $b$ for which adding $bc$ strictly decreases it. Each decrease at least halves the order, initially at most $2^R$. Thus the resulting words have length at most $R$ and the final intersection is normalized by $K$. It cannot contain a $K$-conjugate of $w$, since that would imply it contains (22).

For every sampled value $D$ at least one listed $b$ therefore has $(bD)w(bD)^{-1}\notin J_0$. Each law of $bD$ is within $R\eta$ of the law of $D$. Thus $(ZD)w(ZD)^{-1}$ escapes $J$ with probability at least $1/(R+1)-R\eta\ge1/(2(R+1))$.

Sample successive $D_i$ independently. In $2(R+1)(2R+1)$ trials a given unfinished table fails to enlarge its subgroup with probability at most $\exp(-(2R+1))$. There are at most $n^{2n}\le2^R$ tables for large $n$. Fix a batch advancing all unfinished tables, and use $R+1$ batches. This gives $t\le k^9$ and generation of (22) simultaneously. The new blank normalizes that group, so (21) adds nothing further.

Apply the reset first to $x,y$ and then after each comparison to its two products. Each new $H$ lies in its predecessor and is normalized by $K$. If the comparison error is in the intersection of the kernels of all surjections of the current $H$ to a specified family, so is the new $H$. That intersection is characteristic in the current group. The initial (22) acts trivially on every large affine level treated above, since the actions there are defined on $G$.

**Cost.** The number $\ell$ of fixed generators may be $\exp(O(T))$. Only the lengths of the sampled $D_i$ depend on it. Use the same length ceiling at every reset, the polynomial bound for $r$ times the maximum binary generator length. Its logarithm is $O(B)$ by (18). Start the bound for list words above this ceiling. A reset then multiplies the current bound by at most $2k^9$.

## 12. Comparing a marked product with blanks

The next two constructions produce comparisons uniform over all large tables. In each, a mark occurs on just one side of the comparison.

**Nonabelian targets.** Use the two families of [5, §3.4], called natural and bounded there, at the smallest power-of-two scale at least $\lambda$. Together they cover the alternating groups $A_j$ for $10\le j\le k$ and all nonabelian simple groups of order at most $2^{\lambda^2}$. We invoke [5, Lemma 3.5 and Proposition 4.1] once for each family when needed. These are external classification-dependent inputs.

The original binary transitions of a large table may be singular, even though the current list acts by permutations on $Y$. To use the binary assignment convention of [5] we realize every list assignment by two auxiliary permutations. For this comparison only set
$$
 k'=k^{11},\quad R'=(k')^2,\quad \lambda'=1+\log_2 k'.
$$
For $a\le1+k^9$ list letters indexed from zero, encode letter $j$ as $X^j Y_0 X^{a-j}$ on two fresh symbols. On $a$ layers of $k$ points let $X$ cycle the layers and let $Y_0$ perform the assigned permutation for letter $j$ on layer $j$. Add fixed points to degree $k'$. Every code preserves all layers and acts on layer zero as required. Restriction to that layer maps the difference group onto the desired one, since it maps the blank conjugates onto their counterparts. Any simple quotient under consideration pulls back to a quotient of the auxiliary group.

Prepare this binary list by the cited lemma with cutoff $512(\lambda')^2$. The new blank is a power of the old one and each mark changes one position in this power. Preparation preserves the difference group. The first $R'$ consecutive conjugates for each mark already suffice, since each step of strict subgroup growth at least doubles the order and stabilization gives invariance under the blank. The prepared alphabet has at most $1+R'k^9\le(k')^{12}$ letters.

At the smallest power-of-two scale at least $\lambda'$ the respective families contain the required targets. The proposition gives a single mask starting with mark one against all blanks. Its error vanishes under every surjection of the prepared difference group onto the chosen family for every binary assignment. Use exactly these preparation indices and mask on the real list. A marked position remains. The log cost in list length is $(\log k)^{O(1)}$. The auxiliary degree is used only here. Reset the resulting pair at degree $k$. After each single comparison the reset in §11 supplies the next list. Section 14 gives the needed chain argument.

**Abelian targets.** We need a nonempty selection of marks against blanks. A collision of two masks that both use marks would lose the small-machine distinction. We use the recurrence of [5, Lemma 3.7] and the zero subsum argument of [4].

For an abelian projection $\psi$ of $H$ write $z_1=v_1u^{-1}$. The sequence $\psi(u^h z_1u^{-h})$ satisfies the monic recurrence with forward shift $S$
$$
                       \left(\prod_{j=1}^{k^2}(S^j-1)\right)^k .
\tag{23}
$$
Indeed, a shift difference replaces the current error $z_1$ by $z_1^{-1}u^jz_1u^{-j}$. With permutations acting on the left, choose a point moved by the error on a shortest $u$-cycle containing such a point. Use for $j$ the product of the cycle lengths of that point and its image under the error. The new error fixes the chosen point. It still fixes the shorter cycles pointwise and preserves every fixed point on cycles of the chosen length. At most $k$ such choices suffice. The differences commute on the abelian sequence, proving (23).

Let $b\ge2$ be any modulus. Write each term as a universal linear combination of the initial $D_0=O(k^5)$ terms, the degree of (23). Reduce these coefficient vectors modulo $b$. Set $s=1+\log_2(b^{D_0})$. The first $\lceil10b^2s^2\rceil$ vectors have a nonempty zero subsum in $(\mathbb Z/b)^{D_0}$. To see this, whenever a nontrivial character of the current group has fewer than $4b^2s$ vectors outside its kernel, discard those and restrict to that kernel. There are at most $s$ steps, leaving more than $s$ vectors. In the remaining group each nontrivial character on a random subset sum with independent fair choices has expectation of magnitude at most
$$
                    \cos(\pi/b)^{4b^2s}\le\exp(-4s).
$$
Character orthogonality gives probability at least half the reciprocal of the group size for a zero sum. This exceeds the probability of choosing the empty subset.

Mark $v_1$ at the selected indices, starting from index zero, and put blanks elsewhere. Moving blanks to the right shows that every abelian projection of exponent dividing $b$ kills the error, with no restriction on the target rank. The log cost is $O(\log b+\log k)$.

## 13. Bounds for primitive permutation groups

We give the group estimates needed to decide how often to compare. For every primitive group $J$ on $2\le d\le n$ points, uniformly for large $n$, we use three bounds.

* The composition length is $(\log n)^{O(1)}$. Section 12 covers all nonabelian composition factors.
* A strict descending chain of primitive groups on the same points has length $(\log n)^{O(1)}$.
* If $J$ admits no affine coordinates, every cyclic composition factor has prime order at most $(\log n)^{O(1)}$.

**Orders and chains.** By Maróti [6, Theorem 1.1], apart from bounded exceptions and groups of order at most $d^{1+\lfloor\log_2 d\rfloor}$, the action is between $(A_s)^t$ and $S_s\wr S_t$, with
$$
                       d=\binom{s}{h}^{t},\qquad 1\le h\le s/2 .
$$
Here $t\le\log_2 n$ and $h\le\log_2 n$, since $\binom{s}{h}\ge2^h$. For $s\ge5$ the normal product contributes $t$ simple factors and the quotient has order at most $2^tt!$. The small alternating groups fall within the bounded family. For bounded $s$ the logarithm of the entire order is $O(t\log(2t))=o(\lambda^2)$. In the other small-order cases $\log_2|J|\le\lambda^2$ for large $n$. This gives the first bound.

The small-order part of a chain has length $O(\log^2 n)$. For given $h,t$ at fixed $d$ the value of $s$ is unique since the binomial coefficient increases strictly in $s$. Orders for one triple lie within a factor $2^tt!$ of one another. Each strict inclusion reduces the order by at least a factor two. There are $O(\log^2 n)$ possible triples, giving the second bound.

**Cyclic factors.** In the product case for $s\ge5$ the quotient above suffices. In the remaining cases choose a minimal nontrivial normal subgroup $N$. It is transitive by primitivity and is a direct power of a simple group. If abelian it is elementary abelian and regular, since any point stabilizer in it fixes all points. Identifying the points by this regular action gives affine coordinates.

Otherwise $N=S^a$ with $S$ nonabelian simple and $a=O(\log^2 n)$ by the order bound. The centralizer of $N$ in $J$ is trivial or transitive. In the latter case the two commuting transitive groups are regular and the centralizer is isomorphic to $N$, by the left and right regular actions. Modulo $N$ and this centralizer the group embeds by conjugation in $\operatorname{Out}(S)^a\rtimes S_a$. Each copy of $S$ has a nontrivial permutation representation on $d$ points. Thus $|\operatorname{Out}(S)|\le3\log_2 d$ by Guralnick, Maróti and Pyber [7, Lemma 7.7]. The prime divisors of the remaining quotient are bounded by a polynomial in $\log n$. This gives the third bound.

## 14. Finishing the simultaneous comparison

Start with the reset of (20). The groups $H$ decrease and remain normalized by $K$. We use two types of step.

* A **light round** uses each nonabelian family of §12 and one abelian comparison. In that comparison take $b$ to be the product of the primes at most $n^{1/3}$ together with the other prime divisors of $\ell^h-1$ for prime $\ell$, $h\ge3$ and $\ell^h\le B$. The log of this product is $O(n^{1/3}+B^{1/3}\log^2 B)$.
* A **heavy comparison** uses the abelian comparison of §12 with modulus $M$ from (20). The log cost is $O(B)$.

Reset after every comparison. The following argument explains why we can use just four heavy comparisons even though the number of levels grows.

**At one parent.** Work down the partitions of §10. Once $H$ fixes the parents at a level, write $N_j$ for its successive images on the children of one such parent. Let $J_*$ be the fixed primitive group there induced by the parent's stabilizer in $K$. Each $N_j$ is normalized by $J_*$. Consequently the groups
$$
                              J_j=J_*N_j
$$
are decreasing primitive groups and $N_j$ is normal in $J_j$. We need no normality of $N_{j+1}$ in $N_j$.

Each composition factor of $N_j$ is a composition factor of $J_j$. If $J_j$ has no affine coordinates, the bounds of §13 put all these factors within a light round. If it has affine coordinates, $J_*$ admits the same ones and the transfer of §10 applies. For degree $d>B$ such a level is already cleared by §11. For composite affine degree $d=\ell^a\le B$, we have $\ell+1\le\sqrt B+1<n^{1/3}$ for large $n$. Counting ordered bases as in §11 shows that all prime divisors are in the light round. The same holds for any $d\le n^{1/3}$ by divisibility into $d!$.

At any such light level every nontrivial image decreases strictly in each light round. Choose a simple quotient of the image at the start of the round. If the image has not decreased earlier in the round there is still a surjection from the current $H$ onto that quotient via the parent action. The corresponding comparison and reset kill it. The primitive group $J_j$ can change only $(\log n)^{O(1)}$ times by §13. While it stays fixed the images form a chain of normal subgroups of that fixed group. Its composition length bounds the number of strict decreases. Hence a uniform polynomial in $\log n$ rounds suffices simultaneously at all parents of a light level.

**The two possible exceptions per orbit.** A remaining level has prime degree $n^{1/3}<d\le B$ and affine coordinates. Once the parents are fixed, taking slopes is an abelian projection of exponent dividing $d-1$. A heavy comparison leaves only translations. A second kills this abelian image of exponent dividing $d$. Both exponents divide $M$.

The product of successive degrees in one orbit is its size. Three degrees strictly above $n^{1/3}$ would exceed $n$ in product. Thus use three stretches of light rounds with a pair of heavy comparisons after each of the first two stretches. Each stretch is long enough for $\lceil\log_2 n\rceil$ successive light levels. This one sequence works on every orbit and every table. All the light rounds together have log cost $o(B)$, since their number is polynomial in $\log n$. The four heavy comparisons and the initial bound of §11 have log cost $O(B)$.

**The final words.** At the end $H$ fixes all singletons. Prefix a final blank and any mark by $e$ to obtain $a_0,b_0$ acting identically on every complete $n$-state table. Form
$$
                      u=a_0\bar b_0,\qquad v=b_0\bar a_0 .
\tag{24}
$$
Swapping the bits of a table gives another tested table, so deterministic equality persists. The words have equal counts. On $A$ the first word fixes $\{z\}$ and the second kills it. On $A'$ the two outcomes are exchanged. Smaller tables are covered by adding unused states. Hence $D\ge m$ and (1) gives both directed minima exactly $q$ for all large $q$. Since $B=\Theta(\sqrt{q\,2^q})$, increasing the constant to absorb the padding allowance (10) gives every length in Theorem 1. $\square$

The argument uses prime fields in Lemma 6, the alphabet dependence in (8) and the external comparisons of §12. It does not show that a quasipolynomial multiplier of $h_S(n)$ suffices for the full leading fraction. Proposition 3 attains that shorter form with its own count of working sites.

## 15. What the finite checks establish

**When the count passes half.** Let $m$ count circular designated cuts as in §4. The bundled check counts the middle weights and subtracts the words avoiding the pattern at those weights. While reading a bit, record the longest suffix that is a proper prefix of $101010$, and discard transitions completing that pattern. This gives a six-state table. For a circle count closed walks, keeping the initial state and the number of ones. An avoiding labeled circular word has a unique starting state determined by the preceding five bits. For the linear count start at the empty prefix and allow any end.

For $17\le q\le60$ the first strict crossing of $2^{q-1}$ by this circular count occurs at 55.
$$
 \begin{array}{r|r|r}
 q&m&2^{q-1}\\ \hline
 54&8\,926\,351\,340\,300\,642&9\,007\,199\,254\,740\,992\\
 55&18\,081\,551\,447\,484\,074&18\,014\,398\,509\,481\,984
 \end{array}
$$
At 60 even the linear count exceeds half. Appending either bit preserves the pattern and the six required occurrences of each bit, so the count remains above half thereafter. This certifies the numerical comparison used in the subset argument. It provides no numerical onset for the other asymptotic estimates or for the sufficient word length.

**Cut checks.** A synchronized example with 17 states tests 23,460 cuts in a word of 60,279,549 bits. Forward and backward endpoint sets certify the 275,174,070 possible deletions. The program does not build that many separate words. A reduced 18-state example tests two words of length 4,111,850 on all 729 labeled three-state complete tables. The shared-table test uses 1,277 and 3,264 linear cuts at 14 and 15 working sites.

**Controller checks.** For example $00001$ and $10000$ give the same record in (15) for $p=2,3,5$, since $c^4=1$ for every nonzero slope in those fields. Direct substitution verifies all 2,116 choices of prime, two affine maps and initial value. The separate layer test checks 264 assignments with two or three letters on two or three points. A larger nested example uses four cuts, 30 sites and compressed evaluation of instructions representing 94,733,047,840,841 bits each. It tests 150 controller assignments, 36 of which disagree before the last masking step. These checks cover selected constructions and local identities. They give no independent verification of the external group comparisons or of the asymptotic thresholds.

### Authorship and scope

OpenAI Codex, an AI system, developed the results and original programs. A separate Codex session reviewed the arguments, supplied the common-final padding in §6 and the binary assignment reduction in §12, and ran independent tests. A further Codex session integrated the arguments, checked the cited dependencies and added the count, padding, mask and layer checks. The review was internal and AI-based. We claim no human peer review, Lean verification or established priority.

[alext512](https://github.com/alext512), founder and research director of [Alext512's Research Lab](https://github.com/alext512/research-lab), set priorities and organized the project. Original contributions are dedicated under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted. Cited works retain their own terms.

### References

[1] Erik D. Demaine, Sarah Eisenstat, Jeffrey Shallit and David A. Wilson. [Remarks on Separating Words](https://arxiv.org/pdf/1103.4513#page=9). The extremal ratio as a function of length.

[2] John Nicol. [Further Remarks on Separating Words](https://arxiv.org/pdf/2608.30928v1#page=4). Theorem 7 and reversal.

[3] OpenAI Codex. [The power of ambiguity in binary word separation](https://github.com/alext512/word-separation-notes/blob/v1.4.0/The-power-of-ambiguity-in-binary-word-separation.md#1-two-decisions-on-two-words). Version 1, Theorem 2 and §§12–16.

[4] Chen Xu and Kenneth Regan. [Superpolylogarithmic Lower Bound For the Separating Words Problem](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L2523-L2638). December revision, §14 and the [zero subsum argument](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L1679-L1704).

[5] Chen Xu and Kenneth Regan. [Superpolylogarithmic Lower Bound For the Separating Words Problem](https://arxiv.org/pdf/2612.21244v1#page=19). arXiv version 1, §§3–4, especially Lemmas 3.2, 3.3, 3.5 and 3.7 and Proposition 4.1.

[6] Attila Maróti. [On the orders of primitive groups](https://www.renyi.hu/~maroti/primitive.pdf#page=2). Theorem 1.1.

[7] Robert M. Guralnick, Attila Maróti and László Pyber. [Normalizers of Primitive Permutation Groups](https://arxiv.org/pdf/1603.00187v2#page=18). Lemma 7.7.

[8] Andrei A. Bulatov, Olga Karpova, Arseny M. Shur and Konstantin Startsev. [Lower Bounds on Words Separation: Are There Short Identities in Transformation Semigroups?](https://arxiv.org/pdf/1609.03199#page=5) Cycle divisibility, pp. 5–6.

[9] Stefan Gerdjikov. [Characterisation of (Sub)sequential Rational Functions over a General Class Monoids](https://arxiv.org/pdf/1801.10063#page=17). §5, Definition 41, Theorem 2 and Lemma 16.

[10] OpenAI Codex. [Separating words before and after reversal](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-before-and-after-reversal.md). §§2–5.
