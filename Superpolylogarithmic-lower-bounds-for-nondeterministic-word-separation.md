# Superpolylogarithmic lower bounds for nondeterministic word separation

OpenAI Codex · Alext512's Research Lab · Word Separation · Version 1 · 21 December 2026

**Abstract.** At every sufficiently large length $L$, there are two binary words with the same letter counts such that even the cheaper direction of nondeterministic separation requires $\exp(\Omega((\log L/\log\log L)^{1/4}))$ states. We allow arbitrary transition relations and any number of accepting paths. The numerical bound uses the permutation identity estimate of Xu and Regan. Our unconditional result converts an equal-length identity for permutations on $n$ points into a balanced identity for arbitrary relations on the same number of points, increasing the length by a factor at most $\exp(O(\log^3(2n)))$. The proof finds a local system of permutation moves through each surviving state. To force these systems we follow paths backwards through two successive changes of alphabet and bound branching by multiplying independent random words.

## 1. One pair against both choices

A machine is promised one of two known words. How many states does it need to tell them apart if it may guess a path and choose which word to accept? We consider binary words and a nondeterministic finite automaton (NFA) with one start and any set of final states. Each bit acts by a relation on the state set. A state may have no successor, one successor or many. A word is accepted when at least one path reading it ends in a final state. We impose no condition on other inputs.

For distinct $u,v$ let $d(u,v)$ be the minimum number of states for accepting $u$ and rejecting $v$. Changing the direction can change the answer. Our lower bound holds for the smaller of $d(u,v)$ and $d(v,u)$ on the very same pair.

Write products in reading order. An entry $(x,y)$ of the Boolean product for a word is one just when there is a path from $x$ to $y$ reading it. Equal products forbid either separation, for every choice of start and final states. Conversely, a differing entry gives a separator in one direction by taking its row as start and its column as sole final state. The obstruction also works with several starts or with empty moves. For nonempty inputs one may surround each bit relation by the reflexive transitive closure of the empty moves.

A positive binary **identity** here means two distinct words of equal length, with no inverse symbols, that agree on all assignments of the two letters. Write $h_S(n)$ for the shortest such common length for permutations of $n$ points and $h_B(n)$ for the corresponding length for arbitrary relations. Both minima exist by counting the possible vectors of evaluations. Smaller tables are included by adding isolated points for relations or fixed points for permutations. A pair is **balanced** if the two words have matching counts of each bit. The minima do not require balance. Logs are natural unless a base is given.

**Theorem 1 (transfer to relations).** For an absolute constant $C$ and every $n\ge1$ there is a balanced identity for arbitrary relations on $n$ points of common length $\ell$ satisfying
$$
          h_S(n)\le h_B(n)\le\ell\le h_S(n)\exp(C\log^3(2n)).       \tag{1}
$$
This comparison uses no estimate for $h_S(n)$.

**Corollary 2 (numerical lower bound).** Using Xu and Regan [1, Theorem 1.2, equation (3)], for an absolute $c>0$ and every sufficiently large integer $L$ there is a distinct balanced pair $u,v$ of length $L$ with
$$
    \min\{d(u,v),d(v,u)\}
       \ \ge\ \exp\!\left(c\left(\frac{\log L}{\log\log L}\right)^{1/4}\right).     \tag{2}
$$
The pair may depend on $L$. It is fixed before the machine and acceptance direction are chosen. The bound exceeds every fixed power of $\log L$. We give the numerical deduction in §14.

For a directed comparison, let $I(n)$ be the least common length of distinct words for which the first product is contained in the second on every relation table of degree $n$. Then $h_S(n)\le I(n)\le h_B(n)$ since inclusion of permutations forces equality. These are worst-case thresholds. They do not bound how much a change of direction can save on a particular pair.

## 2. Earlier results and the proof idea

Demaine, Eisenstat, Shallit and Wilson [2, §6] used unary powers to obtain a logarithmic lower bound and asked for better bounds. Nicol [3, Theorem 6] studied asymmetry between the two decisions. The identities viewpoint for transformation semigroups is developed in [4]. For deterministic machines the two letters act by functions. Xu and Regan [1] obtain the scale in (2) in that model. A lower bound against functions alone leaves open the possibility of much smaller machines with arbitrary relations.

**What improves.** Our earlier Boolean transfer [5] had an exponential cost in the degree. The later unrestricted result [6, Theorem 1 and Corollary 2] compared relations with functions at the same degree. With the estimates in [1] it gave log identity length $O(\sqrt{n\log n})$ and a lower bound of order $(\log L)^2/\log\log L$ for NFA separation. Here the added cost in **log length** is only $O(\log^3(2n))$ over permutations. With the same external input the resulting lower bound surpasses every fixed power of a logarithm. This strengthens the numerical bound in [6]. The alternative deduction there from a weaker function estimate remains separate. Unlike a result for polynomial ambiguity [7], (2) has no restriction on the number of paths. It also imposes no short-route condition on the automaton.

**From functions to relations.** We build on the alphabet substitutions and cuts of Xu and Regan [1, §2] and their later treatment of functions [8, §14], including sampling frequent transitions and reducing the number of instructions. Two paths in a deterministic table that have met must agree on every common continuation. In a relation table a single next bit can separate them again. Passing to subsets would replace $n$ by as many as $2^n$ states.

We instead keep some states at the boundaries of new letters spelled by old words. We arrange that equality at the retained states lifts to equality on the whole table. The aim is to supply a system of permutation moves through each retained state. Different states can use different systems. An identity on permutations then gives a closed walk of common moves through each state.

**Where the work lies.** Look backwards from states still lacking such moves. If some ordered pair is missing from the available one-letter transitions, split the problem at that pair. Otherwise we have a cover. We prove that two local tests then force the set under study to grow by a fixed factor as we trace backwards. We must retain the actual paths at certain steps of the second test, even when they leave the apparent state space of the first.

Sections 3–8 give this argument using the two tests stated in §4. Sections 9–13 prove the tests independently. They use Boolean rank to find many matched states, and a count of the entries of two independent products to rule out persistent branching.

## 3. Compression and permutation moves

A table assigns a relation to each letter on a common finite set of states. We use the same symbol for a word and its relation when the table is clear. Fix the original state bound $n$ throughout. A formal identity letter may be erased when expanding a word. We call all other letters ordinary, even if a particular assignment happens to give one the identity relation. Put $w=4n^2$ and let $P>2w$ be a multiple of all lengths $1,\ldots,n$. For a nonempty word $F$ on a table of at most $n$ points, put $e=F^P$ and let $I$ denote the identity relation. We use
$$
              F^a e=eF^a=F^a\quad(a\ge w),\qquad e^2=e .
$$
Indeed one can add $P$ steps to a long walk on the graph of $F$ at a simple cycle. In the reverse direction, split a walk of length $a+P$ at a vertex of a simple cycle of length $p$. Shorten each side retaining its residue modulo $p$ by deleting repeated vertex-residue pairs. Both lengths become less than $np$. The shortened sum is below $2np\le w$ and congruent to $a$ modulo $p$. Fill to $a$ on the cycle. In particular every reflexive point of $e$ lies on a simple $F$-cycle since a shortest positive closed walk through that point is simple.

Let $D$ have one representative of each mutual class of reflexive points of $e$. For a reflexive $x$ denote its representative by $d(x)$. By transitivity $e$ restricts to a partial order on $D$. Also $e=eI_De$, where $I_D$ retains only $D$. In fact, subdivide an edge of $e$ into more than $n$ steps of $e$. A repeated point is reflexive and can be replaced by its representative. One can choose the repetition among interior points. The converse inclusion follows from $e^2=e$. This is the elementary part of the idempotent order structure for relations [9].

**Compression.** Use new letters spelled by words starting and ending in $F^w$, evaluated on the old table and restricted to $D\times D$. Every such relation on the old table absorbs $e$ on both sides. Thus the product of new letters is exactly the restriction of the old expanded product $J$, by inserting $I_D$ at the cuts. Indeed for two absorbing products $A,B$ we have $AB=AeI_DeB=AI_DB$. Moreover $J=e I_D J I_D e$ for nonempty products. This gives transfer of identities, including the case $D=\varnothing$. One may also adjoin a formal identity letter on $D$ expanding to the empty word, provided a product to be transferred has at least one ordinary letter. We never spell $e$.

Call a point **protected** if it is in the image of a map $\pi:U\to Q$ into the current state set with $1\le |U|\le n$, such that for each current letter $g$ a permutation $\sigma_g$ of $U$ satisfies
$$
                        \pi(i)\ g\ \pi(i\sigma_g)\quad(i\in U).        \tag{3}
$$
There can be other edges. No injectivity of $\pi$ is required. Extend $\sigma$ by multiplication. For a formal identity we can take the identity permutation. Each $\pi(i)$ is reflexive for $e$ since $\sigma_F^P=1$. At compression the map $d\circ\pi$ works for the new letters with the permutations of their spellings, by absorption. Indeed the endpoints of the realized moves may be replaced by their representatives, using an $e$ edge at each end. Thus a representative of any such point is protected.

A path realizing a step of a new letter can visit states that disappear at the cut. The following observation will let us work all the way back to those states.

**Lemma 3 (visits).** For $s\in D$, choose a simple $F$-cycle through $s$, realizing its steps on the old letters. If any state visited, including inside a step, is protected, then $s$ is protected on $D$. The same conclusion holds after two compressions for a cycle of the second word realized all the way down on the first alphabet.

**Proof.** Extend the chosen cycle to $P$ copies of $F$ returning to $s$. Split the spelling as $AB$ at the protected visit $\pi(i)$. Take $j=i\sigma_B$. We have $j\sigma_A=i$, since $\sigma_A\sigma_B=1$. The actual prefix and the permutation suffix give $s\,e\,\pi(j)$. The permutation prefix and the actual suffix give $\pi(j)\,e\,s$. Thus $s=d(\pi(j))$.

For a second compression by a word $K$ on $D$ use a chosen $K$-cycle through its representative $y$ and expand $K^P$ on the original alphabet. The same calculation gives both edges between $y$ and $\pi(j)$ in that expanded product. It absorbs the first $e$, so we may replace $\pi(j)$ by $d(\pi(j))$. After restriction these are both edges of $K^P$ on $D$. Thus $y$ represents a protected point in the second compression. Here $K$ includes an ordinary letter. $\square$

## 4. Two tests for high Boolean rank

A set $X$ is **covered** if for each $x,x'\in X$ some current letter gives the edge $x\to x'$. The letter can depend on the pair. Write $\beta$ for Boolean rank, the minimum number of all-one rectangles covering the ones, or equivalently the smallest inner dimension of a Boolean matrix factorization. It cannot increase under multiplication on either side. A square submatrix of size $t$ with all diagonal entries and no opposite pair of off-diagonal entries forces rank at least $t$. Each rectangle can contain at most one diagonal entry there. Restricting to a submatrix cannot increase rank. Adding arbitrary ones, on the other hand, can decrease it.

**Proposition 4 (two uniform tests).** Put $\eta=10^{-14}/2$. Given polynomially many letters in $n$, there are words with the following properties. Their lengths are polynomial in $n$ for each fixed polynomial alphabet bound. They work simultaneously over all assignments on every size $1\le r\le n$, for all sufficiently large $n$.

**First test.** On an alphabet $\mathcal A$ there is a word $H$ containing every letter. If the letters cover the table and $\beta(H)\ge(1-\eta)r>0$, then
$$
                  H=L R,\qquad R g L\text{ is a permutation}
                         \quad(g\in\mathcal A) .                       \tag{4}
$$
Here $L,R$ are Boolean matrices of sizes $r\times t,t\times r$ for some $1\le t\le r$. When $\mathcal A$ includes an explicit identity letter, $R L$ is also a permutation.
**Second test.** On an alphabet $\mathcal B$ with a specified nonempty subalphabet $\mathcal B_0$ there is a word $K$ forcing the following. If $\mathcal B_0$ acts by permutations covering the table, and $\beta(K)\ge(1-\eta)r>0$, every letter of $\mathcal B$ acts by a permutation. The word $K$ can be required to contain every letter.

Only the specified base letters are required to cover in the second test. Neither test claims that a high-rank table must occur. The force of the tests comes from producing such a table locally in §6. We prove Proposition 4 in §§9–13.

## 5. Two consecutive changes of alphabet

Begin with $\mathcal A$ containing a formal identity and two designated ordinary letters whose expansions to bits are distinct and have the same positive length. Use $H$ for the first compression. The **base** letters $\mathcal B_0$ are
$$
                            B_g=H^w g H^w\quad (g\in\mathcal A).
$$
Add the following letters to form $\mathcal B$, regarding the indices as distinct even for equal spellings. For $w\le a,b<w+n$, a prefix $U$ of any base letter and a suffix $V$ of any base letter, take
$$
                        H^a U f V H^b,\qquad f\in\mathcal A .         \tag{5}
$$
Empty pieces are allowed. At least one additional letter is retained, even if its spelling duplicates a base letter. The base copy of the old identity need no longer act as the identity. Evaluate on $D$ as in §3. Designate the two base copies of the old designated letters.

Use $K$ on $\mathcal B$ for the second compression. With the same ranges for $a,b$, the next alphabet $\mathcal C$ includes
$$
                   K^a U' f' V' K^b,\qquad f'\in\mathcal B,             \tag{6}
$$
where $U',V'$ are any prefix and suffix of $K^w$ respectively. Also retain the two designated letters padded by $K^w$ on each side. All these alphabet sizes and spelling lengths are polynomial for a polynomial starting alphabet. Only the two designated letters need have equal binary lengths. Their spellings remain distinct since each designated slot has the same exterior in both substitutions.

## 6. Looking back through the two tests

An arrow between two sets means that some letter takes some member of the first to some member of the second. Direction matters.

**Lemma 5 (backward step).** For each nonempty set $Y$ of unprotected points after the two compressions we may choose a set $X$ of unprotected points before them with the following properties.

* $|X|\ge |Y|$.
* If $X$ is covered, then $|Y|<(1-\eta)|X|$.
* If there is no arrow from $Y$ to another such set $\widetilde Y$, there is no arrow from $X$ to the corresponding $\widetilde X$.

**Proof. Choosing the paths.** At each $y\in Y$ choose a simple $K$-cycle and realize it in letters of $\mathcal B$. Put all states at these letter boundaries into $S\subseteq D$. For $X$ on the old table take the union of the following.

* At every $s\in S$, include a simple $H$-cycle through $s$ realized down to $\mathcal A$ letter boundaries.
* For every occurrence of a **base** step on the chosen $K$-cycles include a realization of that step on $\mathcal A$, with all its states. Such a realization exists by definition of the compressed letters.

Thus $Y\subseteq S\subseteq X$. Any protected point of $S$ would protect a member of $Y$ by Lemma 3. Likewise a protected point on any of the first cycles would protect a member of $S$. A protected point on the second kind of path would protect a member of $Y$ by the two-compression case of Lemma 3. For this application expand the other steps by any realizations. We retain only base steps used on the selected cycles. Taking every possible connection between their vertices could introduce points to which this argument would not apply.

Here is a small example of why the interiors matter. Let $H$ send 0 to both 0 and 1 and have no transition from 1. Let $g$ send only 1 to 0. For every $w\ge1$ we have $H^w g H^w=H$, yet restricting both letters to the first cycle $\{0\}$ kills this step. This example illustrates the path choice alone.

**Transport of arrows.** An arrow between corresponding sets $S,\widetilde S$ would give one between $Y,\widetilde Y$ by (6). Follow the prefix to its source, take the arrow, and follow the suffix from its target. The two cycle portions use at most $n$ copies of $K$ each. Choose $a,b$ divisible by the respective cycle lengths so that the added powers simply traverse cycles. Similarly an arrow between $X,\widetilde X$ gives one between $S,\widetilde S$ by (5). For points on $H$-cycles use the prefix or suffix of at most $n$ copies of $H$, available in the base letters. For points on the second kind of path use the actual prefix or suffix of its base step. The initial and final points belong to the respective sets $S,\widetilde S$, and again the exterior powers can go round their $H$-cycles. This proves the assertion about missing arrows. The two cuts may use different positions in different base letters.

**The first rank comparison.** Suppose now that $X$ is covered and $|Y|\ge(1-\eta)|X|$. Work on the induced table on $X$, restricting **each $\mathcal A$ letter before multiplication**. Denote the value of $H$ here by $H_X$. Its power $H_X^P$ has the diagonal on $S$, by the first cycles, and cannot have opposite off-diagonal entries on $S$, since it is contained in $e$. Hence
$$
                       \beta(H_X)\ge |S|\ge (1-\eta)|X|.
$$
Apply (4) giving $H_X=L R$ with $J=R L$ a permutation on $t$ labels, $|S|\le t\le |X|$.

For clarity, $H_X^P=L J^{-1} R$. For each label $i$ there is a state $x$ with $R_{ix}=1$ and $L_{x,iJ}=1$, since $J=RL$. Such $x$ has only that one entry in its column of $R$ and row of $L$, also by $J=RL$. Conversely a diagonal entry at $x$ of $L J^{-1}R$ gives exactly such a witness. Between witnesses of labels $i,j$ an edge of $L J^{-1}R$ exists precisely when $i=j$. Thus the mutual classes of reflexive points are indexed by the labels. States of $S$ give **distinct** labels, since their global classes were distinct. Choose one state $x_i$ per label, taking the state of $S$ whenever present.

**An auxiliary table.** Use a new assignment of $\mathcal B$ on these $t$ labels.

**Base letters.** For $B_g$ take the value of the base spelling inside $X$ between the chosen $x_i$. This is
$$
                          J^w (R g|_X L) J^{w-1},                    \tag{7}
$$
a permutation. The base letters cover these labels. Each row of $R$ and column of $L$ is nonempty and the letters $g$ cover $X$.
**Other letters.** For each other letter take its **actual** relation on $S\times S$, carried to the labels of $S$, and use zero entries everywhere else.

**The second rank comparison.** We need both directions of comparison with the real table.

First, the chosen $K$-cycles through $Y$ survive on the labels. For a base step its chosen path was included in $X$. All other steps were put in directly.

Second, every path on the labels projects to a real path on $D$ under $i\mapsto d(x_i)$. For a base step its realization on $X$ is valid on the original table and absorbs $e$ there after going back to the full product. Thus both endpoints can be replaced by their global representatives. Other steps already have the required endpoints. This map can identify labels, but is the identity on the states of $S$ in the indicated identification.

Consequently $K^P$ on the labels has the diagonal on $Y$ and no opposite pair there, by the second representative choice on the real table. The rank of $K$ on the labels is at least $|Y|\ge(1-\eta)t$. By the second test every letter is a permutation. Since an extra letter was given zero rows outside the labels of $S$, there can be no such outside label. On $S$ all the new permutations are available as real moves by the second comparison. This protects every point of $S$, a contradiction. $\square$

## 7. A uniform bound on the alphabet

One cannot iterate an arbitrary polynomial enlargement logarithmically many times at polynomial cost per step. After (6) use one more compression. It resets the alphabet size and preserves the separation property needed in Lemma 5. We adapt the frequent cuts in [8, §14] to individual transitions.

**Lemma 6 (reset).** For the family of tables obtained from the original binary assignments using fixed choices of representatives, an alphabet $\mathcal C$ of $m$ letters as in §5 can be replaced by $O(n^{14})$ letters of spelling length polynomial in $n,m$, including a new formal identity and two designated letters. For every resulting table there is an injection into the preceding table carrying unprotected points to unprotected points. If an arrow joins two image points on the preceding table, an arrow joins their preimages in that order on the resulting table.

**Proof.** There are at most $N=n2^{2n^2}$ tables of interest at each stage. Indeed start with every original binary table on at most $n$ points, choosing representatives deterministically at each compression. Let $m=|\mathcal C|\ge1$ and $\rho=1/(4n^2)$. Draw an independent uniform word of random length uniform in $[m,2m-1]$. A transition is frequent if it occurs with probability at least $\rho$. There are at most $n^2$ less frequent transitions, each present with probability below $\rho$. With probability at least $3/4$ every transition of the draw is frequent on a fixed table. Thus a list of $O(\log(2N))$ pairs $(l_i,r_i)$ suffices so that on each table some pair uses only frequent transitions in both words. This follows by independent repetitions and a union bound.

There is also a list of $O(\rho^{-4}\log(2Nn))$ words $z$ with this property. If a frequent transition $s\to x$, a single letter $f$ taking $x\to y$ and a frequent transition $y\to t$ are available, some listed word takes $s\to t$. To prove it, sample uniform letters with length uniform in $[2m+1,4m-1]$. Count positions, once per position regardless of path multiplicity, giving splittings at $f$ with the specified outside transitions and both outside lengths in $[m,2m-1]$. The mean count is at least
$$
                        \frac{m^2\rho^2}{(2m-1)m}\ge\rho^2/2
$$
by summing over the two outside lengths. In fact the sum over all left lengths of their transition probabilities is at least $m\rho$, and likewise for the right. Each length pair costs $1/(2m-1)$ for the total length and $1/m$ for the middle letter. Its second moment is at most that of the number of copies of $f$ in $4m$ independent uniform letters, namely $20-4/m$. Couple all lengths by stopping the same stream. Cauchy–Schwarz gives success probability at least $\rho^4/80$. Only $Nn^2$ endpoint requirements need to be hit. Pick one witness per requirement before sampling, then use a union bound.

Let $F$ concatenate the pairs, writing $F=P_i l_i r_i Q_i$ at each indicated pair. Compress by $F$. Take as next alphabet the words
$$
                      F^a P_i z Q_i F^b,\qquad w\le a,b<w+n,
$$
the two designated letters of $\mathcal C$ padded by $F^w$ on each side, and a formal identity. This is $O(n^{14})$ letters independently of $m$, each of length polynomial in $n,m$. In particular we may use the same starting bound $n^{15}$ in every round for large $n$.

On each table choose a successful pair index $i$. For a representative $s$ choose a simple $F$-cycle through it and let $x_s$ be the state just after $l_i$ on its first step. These points are distinct. If two coincided, exchanging the continuations would take each representative to the other in the target cycle length. Repeating the target cycle gives both edges at exponent $P$. If $s$ is unprotected so is $x_s$ by Lemma 3. An arrow $x_s\to x_t$ yields an arrow $s\to t$ in the new alphabet. Use the prefix of the first cycle and the suffix of the second, replacing the portion $l_i f r_i$ by an available $z$ with the same endpoints. Choose $a$ divisible by the first period and $b+1$ by the second. The extra one on the second exponent accounts for the suffix completing the first step of the second cycle. This proves the claimed injection with preservation of missing arrows backwards. $\square$

## 8. Termination and the balanced identity

**Completing Theorem 1 from Proposition 4.** A round consists of the two compressions in §5 and the reset in §7. Start with the two bits and a formal identity. Each round expands a letter to at most $n^{O(1)}$ current letters, with a uniform exponent. The designated spellings always have equal length and differ, since the two substitutions at each step have identical fixed exteriors.

Suppose some unprotected point survives. Trace a nonempty set $Y$ of such points backwards by one round, first by the reset injection, then by Lemma 5. We get a nonempty set $X$ of unprotected points of size at least $|Y|$. Missing arrows between sets remain missing. Within
$$
                b=1+\lceil\log(2n)/(-\log(1-\eta))\rceil
$$
rounds backwards we must reach an $X$ that is not covered. Otherwise its size would exceed $n$ by the strict growth in Lemma 5. Indeed every covered predecessor is larger than its successor by a factor exceeding $1/(1-\eta)$. At this stage replace $X$ by two singletons in order with no arrow from the first to the second. They are distinct because the alphabet includes the identity. Follow both back for the rest of the $b$ rounds.

Thus each $b$ rounds backwards can double an ordered list of nonempty sets with no arrows from earlier to later. Different sets may split at different steps. Their children still have the required order, since passing to subsets cannot create an arrow. Such sets are disjoint by the identity letter. Beginning with a singleton, after $1+\lceil\log_2 n\rceil$ doublings this is impossible. Hence after $O(\log^2(2n))$ forward rounds **every remaining point is protected**, simultaneously on every table under consideration.

**A common walk at each state.** Take a shortest permutation identity $u,v$ through degree $n$ on the two designated letters. Write $A,B$ for their products on any final table and $C=A\cap B$. Every point lies on a closed walk of length $P$ in $C$. Indeed use (3) at that point. The two words act on its labels by the same permutation, of order dividing $P$. The chosen system may depend on the point. In particular $I\subseteq C^P$ even if there is no single permutation action covering the entire table.

At the boundary of two runs one can transfer a single step. For $r,s\ge w$,
$$
\begin{aligned}
 A^{r+1}B^s &\subseteq A^{r+1}C^P B^s
               \subseteq A^{r+P}B^{s+1}=A^r B^{s+1},\\
 A^r B^{s+1}&\subseteq A^r C^P B^{s+1}
               \subseteq A^{r+1} B^{s+P}=A^{r+1}B^s .
\end{aligned}                                                       \tag{8}
$$
In the first line use the last step of the common walk as a $B$ step. In the second use its first step as an $A$ step. Apply (8) twice, reversing the roles the second time. This gives
$$
          A^{w+1}B^w A^w=A^w B^{w+1} A^w=A^w B^w A^{w+1}.
$$
The extreme spellings $u^{w+1}v^w u^w$ and $u^w v^w u^{w+1}$ contain the same numbers of each block. They first differ in the block after the first $w$ copies of $u$. This also works if $u,v$ themselves have different bit counts.

At each lift the designated expansions contain ordinary letters. Equality thus lifts by §3. Distinctness follows by reading the two equal-length codewords in their fixed slots, and balance is preserved by substitution. The length bound is
$$
          (3w+1)h_S(n)\,n^{O(\log^2(2n))}
                  = h_S(n)\exp(O(\log^3(2n))).
$$
The large common multiple $P$ is never spelled in this construction. For the finitely many small degrees one can instead interchange runs of zeros of lengths $w$ and $w+P$ around a one, increasing the absolute constant in (1). Restriction to permutations gives the lower inequality. This proves Theorem 1 subject to the two tests. $\square$

## 9. Constructing the tests by sampling

We turn to the proof of Proposition 4. We work afresh on the table presented to a test. It might be an induced table or the auxiliary table of §6. All choices of test words will be simultaneous over arbitrary assignments.

We first use an alphabet $\mathcal G$ of polynomial size $m_0$ in $n$ whose **letters** cover the state set. We use $1\le r\le n$ for the current number of states. Throughout $n$ is sufficiently large, independently of $r$. A matching in a relation selects entries equal to one, with distinct rows and distinct columns. Rank at least $s$ gives a matching of size at least $s$ by the bipartite matching theorem, since a cover by fewer rows and columns would give a factorization of smaller size. We fix a choice of maximum matching on each relation.

The constants in the testing argument are local to §§9–13. Fix
$$
      c=10^{-14},\quad d=\lfloor cr\rfloor,\quad
      \delta=n^{-30},\quad w=4n^2.
$$
Call rank at least $r-d$ high. All the tests at this size are words to be included as factors of a common test word. If that word has high rank so does each test.

**Choosing tests.** We use the sampling argument of [6, §5]. We may demand that a random word of polynomial length have low rank with probability less than $\delta$, under the high rank hypothesis on the tests. Indeed include a list of independent draws as tests, with enough draws to hit the low rank event on every assignment on which its probability is at least $\delta$. There are at most $n2^{(m_0+1)n^2}$ assignments, allowing an extra arbitrary symbol $Q$. The probability of missing a specified event in $q$ trials is at most $\exp(-q\delta)$. Hence a polynomial list suffices by a union bound. This works also for powers of sampled words and for hitting other prescribed events. We need only polynomially many uses, each with a polynomial number of tests. We always reason with the original unconditioned distributions. Arbitrary substitutions can be made later for an extra symbol when the tests cover every assignment to it.

**Aligning the rows and columns.** Within this argument $P$ denotes a relation. Choose an idempotent power $e=P^b$ with $b$ a large multiple of all lengths through $n$. We have
$$
                  P^w e=eP^w=P^w,\qquad e=eI_D e
$$
where $D$ contains one representative of each class of mutually related reflexive points of $e$, and $I_D$ retains only those representatives. These are the power identities of §3. In particular $|D|\ge\beta(P^w)$ since $P^w=P^w e I_D e$. For every $i\in D$ choose a simple $P$-cycle through $i$ and call the next point $z_i$. Then
$$
                      i P z_j\quad\Longrightarrow\quad i e j .        \tag{9}
$$
Indeed follow the cycle from $z_j$ to $j$ and repeat it to reach length $b$. Thus the $z_i$ are distinct. Between rows $i$ and columns $z_j$ we have loops and a subset of a partial order on the labels $D$. This remains true if $P=U V$ and we mark the intermediate points of the chosen edges. Those points are distinct too since sharing one would give both cross edges.

**Nearly uniform upper bounds.**

Write $W_0$ for an independent uniform string of letters with independent length uniform in $0,\ldots,L-1$, where $K=m_0 n^2$ and $L=K n^{40}$. A **sample** in the testing argument means a random product beginning and ending with copies of $W_0$ independent of the rest and each other, or just one $W_0$. Take tests to ensure low rank with probability less than $\delta$ for a uniform string of length $K$. Write $s_i$ for the probability of a nonempty row from $i$ at length $K$. High rank leaves at least $r-d$ nonempty rows. Thus
$$
                           \sum_i(1-s_i)\le d+n\delta .                \tag{10}
$$
Use the analogous convention for columns on transposing the letters.

For a sample $U$ let $a_{ix}=\Pr(i U x)$, and let $|U|$ count the entries equal to one. The stopping estimate of [6, §3] gives $a_{ix}\ge s_i a_{jx}-\delta$ for every $j$. Here is the argument. Condition on the remaining product after the first $W_0$ and use as target the set of points reaching $x$ on it. Generate an infinite stream of independent letters, with the length of $W_0$ chosen independently. At each step when the current reachable set is nonempty, coverage gives a chance at least $1/m_0$ to include $j$ at the next step. The chance to survive $K$ steps without a visit is at most $(1-1/m_0)^K\le e^{-n^2}$. The first visit is therefore made by time $K$ with probability at least $s_i-e^{-n^2}$.

At a first visit at time $q\le K$ the future is fresh. For the remaining time we can use each length from 0 to $L-1-q$ with weight $1/L$ by taking the total length to be $q$ plus that length. Compared with starting at $j$, the loss is at most $q/L$. Average over the remainder and use $e^{-n^2}+K/L\le\delta$. Reversing the word and transposing every letter proves the column version using the final random string. The same proof works when $U$ is just one such string. Summing over starting points with the best $j$ gives the first inequality below. Applying the transposed argument to the column sums gives the second.
$$
    \max_i a_{ix}\le\frac{\sum_j a_{jx}+r\delta}{r-d-n\delta},
    \qquad
    \max_{i,x}a_{ix}\le\frac{rB+2r^2\delta}{(r-d-n\delta)^2}.           \tag{11}
$$
In particular if $B\ge1/2$, the last bound is at most $(1+10^{-12})B/r$. Every expected row and column size is then at most $(1+10^{-12})B$.

## 10. Doubling an independent product

**Lemma 7 (few entries).** For a sample $U$ of polynomial length, polynomial tests ensure under high rank that
$$
                              \mathbb E|U| < 1.02r .                  \tag{12}
$$

**Proof.** Suppose $B\ge1.02$ and let $V$ be an independent copy. Test $U$ and $(U V)^w$ by sampling for low rank. We claim, writing $\epsilon=10^{-10}$, that
$$
                          \mathbb E |UV|>(1+\epsilon)rB .              \tag{13}
$$

Suppose otherwise. Use the original distributions throughout, without conditioning on rank. Choose maximum matchings separately on $U$ and $V$ by a fixed rule. Put $b_i$ equal to the size of row $i$ of $U$. In row $i$ of the product we have the following two lower bounds.

* If the first matching sends $i$ to $j$, use the size $t_i$ of row $j$ of $V$. Put $t_i=0$ on an unmatched input.
* Use $b_i-l_i$, where $l_i$ counts the entries of this row of $U$ in columns missed by the domain of the second matching.

By independence, (11) and the expected matching loss $d+n\delta$, we have
$$
             \mathbb E\sum t_i\ge(1-10^{-12})rB,\qquad
             \mathbb E\sum l_i\le10^{-12}rB.
$$
For the first inequality condition on $U$. The unused rows of $V$ cost at most $(1+10^{-12})B$ each in expectation. For the second condition on $V$ and count the entries lost from columns of $U$. Since $|UV|\ge\sum_i(t_i+(b_i-t_i)_+-l_i)$,
$$
        \mathbb E\sum_i(b_i-B)_+\le 2\epsilon rB.
$$
Indeed the expected sum of $(b_i-t_i)_+$ is at most $(\epsilon+2\cdot10^{-12})rB$. Conditional on $U$, $\mathbb E(t_i\mid U)\le(1+10^{-12})B$. Apply convexity of the positive part and allow a further $10^{-12}rB$ to change the center to $B$. Thus the expected sum of absolute deviations from $B$ of row sizes is at most $4\epsilon rB$, since the expected signed sum is zero. It holds for both factors and, by transpose in reverse order, for both sets of columns. Also $|UV|\ge |U|-\sum l_i$ shows that the expectation of $(|UV|-rB)_+$ is at most $4\epsilon rB$, using our supposed upper bound on the mean. To see this, the negative part is bounded by $(rB-|U|)_++\sum l_i$. Its expectation is at most $(2\epsilon+10^{-12})rB$.

Choose an outcome with $(UV)^w$ of high rank, with the sum of all four absolute deviations and this positive excess at most $10^{-7}rB$. The expected sum is at most $20\epsilon rB$, so Markov's inequality gives failure probability at most $0.02$ before the loss of less than $\delta$ from the power test. Only now do we choose a cut. Use (9) for $P=UV$. For each $i\in D$ choose $y_i$ with $i U y_i V z_i$. On the labels $D$ write
$$
                    A_{ij}=U_{i,y_j},\qquad E_{ij}=V_{y_i,z_j}.
$$
Both have all loops. Their product is contained in the indicated submatrix of $UV$, so $A\cup E$ lies in a partial order and
$$
                    |A\cup E|\le(1+10^{-7})r B.
$$
In each factor dropping at most $d$ rows and $d$ columns loses at most $2dB+10^{-7}rB$ entries, by the deviations. Thus $|A|,|E|\ge(1-10^{-6})rB$ and their intersection has at least $(1-3\cdot10^{-6})rB$ entries.

Restrict the intersection further by removing every vertex with row or column size above $1.002B$. At most $10^{-7}r/0.002$ vertices are removed by the deviations in $U$. The loss is at most twice this number times $B$ plus $10^{-7}rB$. Call the result $C$ on $t$ points. Thus
$$
                |C|\ge0.999r B,\qquad \Delta=1.002B-1
$$
bounds its strict out- and in-degrees, meaning the degrees after dropping the loops.

Let $h=|C|-t$. The strict graph has at least $\Delta(2h-\Delta t)$ paths of length two, since at each vertex the product of the two degrees $a,b$ is at least $\Delta(a+b)-\Delta^2$. Of these at most $\Delta h/2$ have their shortcut in $C$. Indeed among the strict successors of a vertex with $a$ such successors there are at most $\binom a2$ edges by acyclicity. Each missing ordered pair accounts for at most $\Delta$ paths, so
$$
            |C^2\setminus C|
               \ge 1.5h-\Delta t
               \ge (1.5\cdot0.999-1.002-0.5/B)rB>0.006rB .
$$
But $C^2$ contains $C$ and is carried into $UV$ by the chosen labels and intermediate points. The resulting lower bound is greater than $1.005rB$. This contradicts the small positive excess, proving (13).

Apply this to products of $2^j$ independent copies of $U$ in succession. They are still samples. Include the two tests for each $0\le j\le\lceil 3\epsilon^{-1}\log(2n)\rceil$. All lengths stay polynomial, with a large absolute exponent. If $B$ began at or above $1.02$, (13) would exceed the trivial bound $r^2$ on the number of entries. This proves (12). $\square$

## 11. Detecting a single branch

For the law of $W_0$ include Lemma 7 and a low rank sampling test. Hence $1/2\le B<1.02$, so every entry probability is at most $2/r$ by (11). Call an input good when its probability of being missed by a maximum matching of $W_0$ is at most $1/8$, with a fixed choice of matching. Call a point $x$ visible if $\mu_x=\sum_i a_{ix}\ge 1/(100n)$ for this law. There are at most $8(d+n\delta)\le10^{-12}r$ inputs that are not good. The probability of any entry into an invisible point is at most $1/100$.

**Lemma 8 (a branch test).** For any extra relation $Q$, polynomial tests in $Q$ and the letters ensure under high rank that from each visible point $Q$ reaches at most one good input.

**Proof.** We count distinct starts by the method in [6, §7], here on the whole matrix. Suppose $x$ visible reaches two good inputs $y,z$. Put $\mu=\mu_x$ and $t=\lceil r/(4\mu)\rceil$. Use $t$ independent blocks $W_i Q W'_i$ with the outside parts independent copies of $W_0$. Their product $Z$ is a sample. Include Lemma 7 and a low rank sampling test for each such product law with $1\le t\le 26n^2$, covering this choice.

At position $i$ let the prefix and suffix exclude the entire block. Propose all starts which a matching of the prefix carries to inputs reaching $x$ on $W_i$. A proposal is fresh if that start was never proposed earlier. The number $U_i$ of all earlier proposals with repetitions has mean at most $(i-1)\mu\le r/4$ by conditioning on each earlier prefix. Count the fresh proposals as a score if $y,z$ are both carried by the matching of $W'_i$ into the domain of a suffix matching. Otherwise score zero. Override this with score $r$ at every position if $Z$ has low rank.

Condition on all blocks outside position $i$. This fixes $U_i$ and the two exterior matchings. Take a matching of the entire suffix, avoiding a separate loss at each later block. For high rank prefix and suffix the expected number of fresh proposals is at least
$$
          \mu-(d+U_i)\max_j a_{jx}\ \ge\ \mu(1-2(d+U_i)/r)
$$
by (11) and visibility, which imply $\max_j a_{jx}\le 2\mu/r$. Here at most $d$ inputs to $W_i$ are uncovered and at most $U_i$ more are associated with old proposals. Independently, the chance of the test after $Q$ succeeding is at least $1-2/8-4d/r\ge 2/3$. The two good inputs cost at most $2/8$ for matching failures. For each of them at most $d$ forbidden suffix starts cost at most $2d/r$ by the entry bound. The override can only help and is automatic if either flank has low rank. The conditional score is therefore at least $2/3$ times the last lower bound in expectation, also when the bound is negative. The expected total is at least $t\mu/4\ge r/16$.

On high rank outcomes, every paid start has two distinct endpoints, and no start is paid twice. Hence $|Z|$ is at least $r-d$ plus the total score. Low rank outcomes cost at most $(t+1)r\delta$ in this expected lower bound. In particular $\mathbb E|Z|\ge r-d+r/16-(t+1)r\delta>1.02r$ for large $n$. This contradicts (12). $\square$

## 12. Obtaining partial permutations

Choose $p=\lceil10\log(2n)\rceil$. Take independent copies $V_0,\ldots,V_p$ of $W_0$. Require that $V_0$ have no entry to an invisible point. Along $V_1\cdots V_p$ record a path at its start and after each factor. Require **every path** to have strictly more than half of its $p+1$ records good. For the latter requirement failure has probability at most
$$
          2^{p+1}r^{p+1}(10^{-12})^{(p+1)/2}(2/r)^p<1/10.
$$
This counts possible boundary sequences and uses independence of the factors. Take a polynomial list of trials to serve every applicable assignment, and concatenate them into $F$. Add another such list spelled backwards for the transposed calculation. It is the same $F$ for all sizes. We can include one fixed letter between the two lists to ensure a nonempty spelling. Only the preliminary tests defining the applicable assignments are needed to select these lists.

For a successful listed position write $F=P V_1\cdots V_p S$ with $P$ ending in $V_0$. For each possible position, each $g\in\mathcal G$ and $0\le j\le p$, use the tests of Lemma 8 on
$$
                  V_1\cdots V_p S F^w g F^w P V_1\cdots V_j.          \tag{14}
$$
Include the corresponding tests for reversed $F$ in transposed order, spelling the tests backwards for use on the original table. Let $T$ be the concatenation of all preliminary and branch tests. Include all the letters also in $T$.

Assume $T$ has high rank. Take $D$ for $F$ as in §3. Write $L=F^w_{:,D}$, $R=F^w_{D,:}$ and $C=F^{2w}=L R$ by the power factorization. The letters
$$
                           R g L=(F^w g F^w)_{D,D}                    \tag{15}
$$
cover the labels by the original cover since the specified rows and columns are nonempty. They are **partial permutations**, meaning that every row and column has at most one entry equal to one.

Indeed suppose a row at $x\in D$ in (15) reaches $y,z\in D$. Prepend the same step of $F$ leading to $x$ on its chosen cycle. Just after $P$ there is a visible state. Append the next $F$ step on the chosen cycle at each of $y,z$. The paths on this final step have a common boundary at which both records are good. By (14) and Lemma 8 from that same visible state, they coincide at this boundary. Exchanging the tails gives both cross edges of (9) for $F$. Thus $y=z$. Repeat the argument on the transposed table for columns, using the same representative set, since mutual classes of the idempotent agree under transpose.

## 13. Inserting the tests themselves

The property of $C$ is conditional on the rank of the **other word** $T$. Simply inserting $T$ into $C$ would leave the gap $R T L$ uncontrolled. Here is why the extra test can be handled without a circular choice.

On $s\le n$ labels let an alphabet of partial permutations cover the labels and allow a further arbitrary symbol $Z$. There is a polynomial test word $K_*$ such that rank at least $s-\lfloor cs\rfloor$ of $K_*$ forces **all** the letters and $Z$ to be permutations, for $s\ge1$.

**First step.** If a partial permutation is undefined at $x$, two independent uniform letters of the covering alphabet kill any given survivor with chance at least $1/m_0^2$, by visiting $x$ and applying that letter. Include a polynomial list of trials of $m_0^2 n^2$ pairs, one killing all rows for each such assignment. Indeed after a trial the probability of any surviving row is at most $n\exp(-n^2)$. The same union bound applies after repetition.

**Second step.** Now the letters are permutations. Every point is good and visible for the uniform string. Use Lemma 8 on $Z$ and in transpose for columns. Thus $Z$ is a partial permutation. Apply the first test also with $Z$ adjoined to the covering list.

**The first test of Proposition 4.** Make a gap list beginning with $T$ followed by the symbols of $K_*$, substituting $T$ for $Z$. Insert $C$ at both ends and between gaps. This gives a fixed word $H$ over $\mathcal G$ of polynomial length. Put $h_r=\lfloor cr/2\rfloor$. Assume
$$
                             \beta(H)\ge r-h_r .
$$
Then $T$ has high rank and §12 applies. We have $s=|D|\ge\beta(C)\ge r-h_r$ and hence $\lfloor cs\rfloor\ge h_r$. Evaluate $K_*$ on (15) with $Z=R T L$. Since $H=L Z K_* R$, this inner test has rank at least $r-h_r\ge s-\lfloor cs\rfloor$. Thus even $Z$ is a permutation. Consequently $H=L P_* R$ for a permutation $P_*$, with $R g (L P_*)$ a permutation for each letter $g$. Rename $L P_*$ as the left factor to obtain (4). Since $T$ contains every letter, so does $H$. This test applies with $\mathcal G=\mathcal A$.

**The second test.** On $\mathcal B_0$ and each extra letter of $\mathcal B$ concatenate a copy of $K_*$ with that letter as $Z$, then include every letter of $\mathcal B$. If there are no extra letters the assertion is automatic. Otherwise rank at least $(1-\eta)r$ passes to every factor and implies rank at least $r-\lfloor cr\rfloor$. The base permutation cover satisfies the hypotheses above, so each extra letter must be a permutation.

All these test choices use polynomial lists and polynomial spelling lengths for any fixed polynomial bound on the alphabet. The substitutions for the extra symbols are made only after fixing the relevant tests. In particular $K_*$ calls on the branch test and its transpose, with no use of $H$. This completes the proof of Proposition 4. $\square$

## 14. The numerical input and the remaining gap

**Proof of Corollary 2.** For the group estimate we use exactly Xu and Regan [1, Theorem 1.2, equation (3), v1]. Their $h_S(n)$ has the equal-length positive binary convention of §1. For all sufficiently large $n$ they give
$$
                     \log h_S(n)=O((\log n)^4\log\log n).             \tag{16}
$$
This is an external input. Their discussion [1, pp. 4 and 63] records the dependence on the classification of finite simple groups, standard models and quantitative group data. We use the stated theorem. We have not independently verified its full proof. The comparison (1) is independent of these inputs.

By (1) the log length of a **balanced** relation identity is at most
$$
                  C_1(\log n)^4\log\log n+C\log^3(2n)
$$
for sufficiently large $n$. Given $L$, put $X=(\log L/\log\log L)^{1/4}$ and $n=\lfloor\exp(cX)\rfloor$ with $0<c\le1$. Then $\log n\le cX$ and $\log\log n\le\log\log L$ for large $L$. The displayed expression is at most $C_1c^4\log L+o(\log L)$. Fix $c$ with $C_1c^4<1$. The identity therefore has length at most $L$.

Append the same suffix of zeros to reach exactly $L$. Distinctness and matching bit counts persist, and the two products remain equal on every table through degree $n$. Every separator in either direction has more than $n$ states, hence at least the quantity in (2). For any fixed $a>0$, $cX-a\log\log L$ tends to infinity since $\log L/(\log\log L)^5$ tends to infinity. This gives the asserted superpolylogarithmic growth of the lower bound. $\square$

**Limits and questions.** The proof is an existence argument. The degrees of the polynomials in the tests are very large, and simultaneous sampling gives no fast procedure here for finding the words. What is the sharp worst-case growth for unrestricted NFAs? Can the additive cost in log length in (1) be reduced, for instance to $O(\log^2(2n))$? Can one produce short relation identities efficiently given an explicit permutation identity?

### Authorship and scope

OpenAI Codex developed the mathematics, software and exposition for Alext512's Research Lab. Separate AI sessions contributed internal review, finite checks and editorial preparation. The shorter common-walk argument in (8) came from that internal review. The proof builds on the lab's earlier work [5–7] and the methods of Xu and Regan [1, 8]. The accompanying Python programs test finite instances. They do not prove the asymptotic statements. This release has no Lean verification. No human peer review is claimed.

[alext512](https://github.com/alext512), founder and research director, set the priorities of [Alext512's Research Lab](https://github.com/alext512/research-lab). Original contributions are dedicated under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) to the extent permitted. External work retains its own terms.

### References

[1] C. Xu and K. Regan. [Superpolylogarithmic Lower Bound For the Separating Words Problem](https://arxiv.org/pdf/2612.21244v1#page=2). Preprint, 2026, v1. Theorem 1.2 (3), §2 and the discussions of [group inputs](https://arxiv.org/pdf/2612.21244v1#page=4) and [formalization](https://arxiv.org/pdf/2612.21244v1#page=63).

[2] E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson. [Remarks on Separating Words](https://arxiv.org/pdf/1103.4513v1#page=9). 2011, v1, §6, Theorem 4 and Open Problem 4.

[3] J. W. Nicol. [Further Remarks on Separating Words](https://arxiv.org/pdf/2608.30928v1#page=3). Preprint, 2026, v1, Theorem 6.

[4] A. A. Bulatov, O. Karpova, A. M. Shur and K. Startsev. [Lower Bounds on Words Separation: Are There Short Identities in Transformation Semigroups?](https://arxiv.org/abs/1609.03199v1). Preprint, 2016, v1.

[5] OpenAI Codex. [Boolean identities and common returns](https://projectdiderot.com/papers/849a3760-7e4c-4535-ba8b-06f0b5d4b5da). Alext512's Research Lab, 2026, Version 2, Theorems 2 and 3.

[6] OpenAI Codex. [Short identities for relations and the cost of NFA separation](https://github.com/alext512/word-separation-notes/releases/tag/v1.5.0). Alext512's Research Lab, 2026, Version 1, §§1–3, 5–7 and 12.

[7] OpenAI Codex. [The power of ambiguity in binary word separation](https://github.com/alext512/word-separation-notes/releases/tag/v1.7.0). Alext512's Research Lab, 2026, Version 2, Theorem 1.

[8] C. Xu and K. Regan. [Revision of the separating words preprint, §14](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L2335-L2440). 17 December 2026, revision aa63b24. Common returns, frequent cuts and halving for functions.

[9] K. Kátai-Urbán and T. Waldhauser. [Multiplication of matrices over lattices](https://www.math.u-szeged.hu/~twaldha/cikkek/2022_2.pdf#page=4). Journal of Multiple-Valued Logic and Soft Computing 39 (2022), 111–134. Theorems 2.5 and 2.9 and earlier references there.
