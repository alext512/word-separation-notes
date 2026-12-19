"""Shortest first returns, minimum cuts and products of Hall relations."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations, combinations
from random import Random
import sys


def words(lo, hi):
    for k in range(lo, hi+1):
        for u in product("01", repeat=k):
            yield "".join(u)


def shortest(w):
    # For d <= |w| the unique candidate is the length-d suffix of w.
    # At d = |w|+1 the only candidates are bit+w. Each initial bit has
    # already supplied a first return by the end of w+bit+w.
    out = []
    for a in [w[-k:] for k in range(1, len(w)+1)] + ['0'+w, '1'+w]:
        if (w+a).find(w, 1) == len(a):
            out.append(a)
            if len(out) == 2:
                return out
    raise AssertionError(w)


def markers():
    counts = Counter()
    for W in words(1, 13):
        counts["larger words"] += 1
        P, Q = map(len, shortest(W))
        for k in range(1, len(W)-1):
            starts = {}
            for i in range(len(W)-k+1):
                starts.setdefault(W[i:i+k], []).append(i)
            for w, occ in starts.items():
                if len(occ) < 3:
                    continue
                gaps = [W[i+k:j+k] for i, j in zip(occ, occ[1:])]
                if len(set(gaps)) < 2:
                    continue
                p, q = map(len, shortest(w))
                slack = len(W)-k-p-q, P-p-q, Q-2*p-q
                assert min(slack) >= 0, (W, w, slack)
                counts["admissible (W,w)"] += 1
                counts["trim at both ends"] += int(occ[0]>0 and occ[-1]+k<len(W))
                counts["all sharp"] += int(max(slack)==0)
                counts["overlap"] += int(min(map(len, gaps)) < k)
    for w in words(1, 8):
        # Directly enumerate appended strings through length |w|+1.
        first = [a for a in words(1, len(w)+1) if (w+a).find(w, 1) == len(a)]
        a, b = shortest(w)
        assert [a,b] == first[:2]
        for c in (a+b, b+a):
            assert shortest(w+c) == [c, a+c]
        counts["words checked in both orders"] += 1
    print("markers", dict(counts))
    w, a, b = "0", "0", "10"
    for i in range(8):
        assert shortest(w) == [a,b] and not a.startswith(b) and not b.startswith(a)
        assert a+b != b+a
        print("stage, |w|, p, q", i, len(w), len(a), len(b))
        w, a, b = w+a+b, a+b, a+a+b


# Direct dynamic program for smallest source side. At each layer keep the
# forced inputs I (all at the start, successors of previous outputs otherwise).
# Extra inputs can only increase cost or leave it unchanged. An output
# outside I can be deleted without adding cost or forcing more inputs.
# Thus the inclusion-smallest solution is among O subset I. Intersect all
# optimal output masks at each decision, retain independent time/state labels.
def check_table(n, t, cases, counts):
    states = range(n)
    full = (1<<n)-1

    def members(mask):
        return [v for v in states if mask>>v&1]

    def image(mask, letter):
        r = 0
        for v in members(mask):
            r |= t[int(letter)][v]
        return r

    @lru_cache(None)
    def cost(word, I):
        if not word:
            return I.bit_count(), 0
        best, out = n+1, full
        for O in range(1<<n):
            if O & ~I:
                continue
            c = (I^O).bit_count() + cost(word[1:], image(O,word[0]))[0]
            if c < best:
                best, out = c, O
            elif c == best:
                out &= O
        return best, out

    @lru_cache(None)
    def rank(word):
        return cost(word,full)[0]

    def side(word):
        I, A, cut = full, set(), []
        for j in range(len(word)+1):
            O = cost(word[j:], I)[1]
            A.update((j,i,0) for i in members(I))
            A.update((j,i,1) for i in members(O))
            cut.extend((j,i) for i in members(I&~O))
            if j < len(word):
                I = image(O,word[j])
        assert len(cut) == rank(word)
        return A, cut

    @lru_cache(None)
    def reaches(i, word):
        s = 1<<i
        for x in word:
            s = image(s,x)
        return s

    def links(word, C, D):
        return {(i,j) for i,(l,u) in enumerate(C) for j,(r,v) in enumerate(D)
                if l <= r and (reaches(u,word[l:r])>>v)&1}

    def compose(R,S):
        return {(i,k) for i,j in R for h,k in S if j==h}

    # Independent disjoint paths by evolving all possible occupied subsets.
    @lru_cache(None)
    def packing(word):
        for k in range(n,0,-1):
            pool = set(combinations(states,k))
            for x in word:
                nxt = set()
                for subset in pool:
                    for Y in product(*(members(t[int(x)][v]) for v in subset)):
                        if len(set(Y)) == k:
                            nxt.add(tuple(sorted(Y)))
                pool = nxt
                if not pool:
                    break
            if pool:
                return k
        return 0

    for w, *returns in cases:
        r = rank(w)
        assert r == packing(w)
        counts["cases"] += 1
        if not r:
            continue
        A, cut = side(w)
        U = links(w, [(0,i) for i in states], cut)
        V = links(w, cut, [(len(w),i) for i in states])
        H = {}
        for a in returns:
            assert (w+a).endswith(w)
            assert rank(w+a) == packing(w+a)
            if rank(w+a) != r:
                continue
            d = len(a)
            assert all(j<d or (j-d,i,e) in A for j,i,e in A)
            D = [(j+d,i) for j,i in cut]
            H[a] = links(w+a, cut, D)
            assert any(all((i,j) in H[a] for i,j in enumerate(P))
                       for P in permutations(range(r)))
            counts["steps"] += 1
            counts["overlapping steps"] += int(d < len(w))
            counts["shared vertices"] += len(set(cut)&set(D))
            counts["multiple cut layers"] += int(len({j for j,i in cut}) > 1)
        if len(H) >= 2:
            counts["two choices"] += 1
        for k in range(4):
            for seq in product(H, repeat=k):
                word = w+"".join(seq)
                R = U
                for a in seq:
                    R = compose(R,H[a])
                assert compose(R,V) == {(i,j) for i in states for j in members(reaches(i,word))}
                counts["factorizations"] += 1
                counts["mixed lists"] += int(len(set(seq)) > 1)
    cost.cache_clear()
    rank.cache_clear()
    reaches.cache_clear()
    packing.cache_clear()


def tables():
    rng = Random(107)
    cases = [(w, *shortest(w)) for w in words(1,3)]
    cases += [("0010","010","0010"), ("0000","0","10000"), ("0101","01","0101")]
    for n, count in [(2,256),(3,300),(4,160)]:
        counts = Counter()
        for k in range(count):
            if n==2:
                t = [tuple((k>>(2*n*a+2*j))&3 for j in range(n)) for a in (0,1)]
            else:
                t = [tuple(rng.randrange(1<<n) for _ in range(n)) for a in (0,1)]
            check_table(n, t, cases, counts)
        print("degree", n, "tables", count, dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(sys.version.split()[0])
    markers()
    tables()
