"""Check protected visits, the two projections, missing arrows and sampled replacements."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations_with_replacement, permutations, product
from math import lcm
from operator import or_
from random import Random

from tables import identity, mul, power, table
from tables import indices, restrict, trans
from tables import add, join, union


def live(f):
    return sum(1 << i for i in range(len(f)) if f[i] >> i & 1)


def reps(e, preferred=0):
    """Use preferred points whenever present."""
    image = {}
    keep = []
    et = trans(e)
    for i in (*indices(preferred), *indices(live(e) & ~preferred)):
        if i not in image:
            for j in indices(e[i] & et[i]):
                image[j] = i
            keep.append(i)
    assert all(image[i] == i for i in indices(preferred))
    return tuple(keep), image


def pack(a, n):
    return sum(row << (i*n) for i, row in enumerate(a))


def certificates(n):
    # Enumerate functions to n states up to relabelling of their domains.
    masks, sets = [], []
    for k in range(1, n+1):
        for pi in combinations_with_replacement(range(n), k):
            choices = set()
            for trg in permutations(pi):
                f = [0]*n
                for a, b in zip(pi, trg):
                    f[a] |= 1 << b
                choices.add(pack(f, n))
            masks.append(choices)
            sets.append(union(1 << i for i in pi))

    @lru_cache(maxsize=16384)
    def good(f):
        mf = pack(f, n)
        return sum(1 << i for i, avail in enumerate(masks)
                   if any(x & ~mf == 0 for x in avail))

    def protected(letters):
        mask = reduce(int.__and__, map(good, letters))
        return union(sets[i] for i in indices(mask))
    return protected


def three_points():
    # Packed monoid. Verify all pairs A,B including partial and empty ones.
    n, w, p = 3, 5, 6
    v = [table(n, x) for x in range(512)]
    m = [[pack(mul(a, b), n) for b in v] for a in v]
    eu = [pack(power(a, p), n) for a in v]
    ws = [pack(power(a, w), n) for a in v]
    ref = [live(a) for a in v]
    one = pack(identity(n), n)
    diag = [pack(tuple(1 << i if x >> i & 1 else 0
                       for i in range(n)), n) for x in range(8)]
    # z and marked z record all paths and those visiting a protected
    # state, respectively. Include visits at the first and last states.
    protected = certificates(n)
    stats = Counter()
    for a, b in product(range(512), repeat=2):
        c = a & b
        if eu[c] & one == one:
            lhs = m[m[ws[a]][a]][ws[a]]
            rhs = m[m[ws[a]][b]][ws[a]]
            assert not (lhs & ~rhs)
            stats["cycle comparisons"] += 1
            stats["strict"] += lhs != rhs
        cover = protected((v[a], v[b]))
        if not cover:
            continue
        stats["some protected"] += 1
        mark = diag[cover]
        # Concatenate two products, propagating the mark in either piece.
        def cat(g, h):
            u, x = g
            t, y = h
            return m[u][t], m[x][t] | m[u][y]

        def marked(letter):
            return letter, m[mark][letter] | m[letter][mark]

        def exp(g, r):
            out = (one, mark)
            for _ in range(r):
                out = cat(out, g)
            return out
        x, y = marked(a), marked(b)
        f = cat(x, y)
        t = exp(f, w)
        e, reached = exp(f, p)
        assert e == eu[m[a][b]]
        assert ref[reached] == ref[m[m[e][mark]][e]]
        stats["protected visits off support"] += (ref[reached] & ~cover).bit_count()

        # K = two base letters and a nonbase padded double letter.
        k = reduce(cat, (t, x, t, t, y, t, t, x, x, t))
        e2, hit = exp(k, p)
        assert e2 == eu[k[0]]
        d, lab = reps(v[e])
        kd = restrict(v[k[0]], d)
        ed = power(kd, p)
        assert ed == restrict(v[e2], d)
        keep, lab2 = reps(ed)
        projected = {lab2[d.index(lab[i])] for i in indices(cover)}
        actual = {j for j in keep if ref[hit] >> d[j] & 1}
        assert actual == projected
        stats["twice off support"] += sum(not (cover >> d[j] & 1) for j in actual)
        stats["collapsed first"] += len(d) < ref[e].bit_count()
        stats["collapsed second"] += len(keep) < live(ed).bit_count()
    print("All pairs on three points", dict(stats))


def prefixes(word, n):
    seen = [identity(n)]
    for g in word:
        seen.append(mul(seen[-1], g))
    return seen


def suffixes(word, n):
    seen = [identity(n)]
    for g in reversed(word):
        seen.append(mul(g, seen[-1]))
    return seen[::-1]


def path_sets(word, n):
    """Elementwise support of paths at each given step and between steps."""
    pre = prefixes(word, n)
    suf = suffixes(word, n)
    return [(u, trans(v)) for u, v in zip(pre, suf)]


def slices(ends, i, j):
    return union(u[i] & v[j] for u, v in ends)


def aggregate(f, middles, letters, n, w):
    # Distribute over the Cartesian product of prefixes, suffixes and
    # exterior powers to compute the entire union of the splice letters.
    powers = add(*(power(f, i) for i in range(w, w+n)))
    pre = add(*(add(*prefixes(z, n)) for z in middles))
    suf = add(*(add(*suffixes(z, n)) for z in middles))
    return join(powers, pre, add(*letters), suf, powers)


def has_arrow(united, xs, ys):
    return any(united[i] & ys for i in indices(xs))


def induced(f, mask):
    return tuple(x & mask if mask >> i & 1 else 0 for i, x in enumerate(f))

def experiment(n, count, rng):
    stats = Counter()
    one = identity(n)
    full = (1 << n)-1
    w = n*n-2*n+2
    p = lcm(*range(1, n+1))*w
    protected = certificates(n)

    for job in range(count):
        def draw():
            if job % 4 == 0:
                return tuple(rng.sample(one, n))
            if job % 4 == 1:
                return tuple(x | rng.randrange(1 << n) & rng.randrange(1 << n)
                             for x in one)
            return tuple(rng.randrange(1 << n) & rng.randrange(1 << n)
                         for _ in range(n))

        gs = [draw(), draw(), one]
        h = [rng.choice(gs) for _ in range(1+job % 3)]
        f = join(*h)
        e = power(f, p)
        d, lab = reps(e)
        if not d:
            continue
        dm = sum(1 << i for i in d)
        bases = [h*w+[g]+h*w for g in gs]
        bval = [induced(join(*b), dm) for b in bases]
        bsteps = [path_sets(b, n) for b in bases]
        base_graph = add(*bval)
        # One extra splice letter, kept formally separate even if its value
        # happens to coincide with a base.
        splice = (h*rng.randrange(w, w+n)
                  + rng.choice(bases)[:rng.randrange(len(bases[0])+1)]
                  + [rng.choice(gs)]
                  + rng.choice(bases)[rng.randrange(len(bases[0])+1):]
                  + h*rng.randrange(w, w+n))
        bval.append(induced(join(*splice), dm))
        commands = [rng.randrange(4) for _ in range(1+job % 5)]
        k = [bval[j] for j in commands]
        kval = join(*k)
        ek = power(kval, p)
        dd, lab2 = reps(ek)
        if not dd:
            continue
        yy = sum(1 << i for i in dd)
        stats["nonempty"] += 1
        bg = induced(aggregate(f, bases, gs, n, w), dm)
        assert not any(x & ~y for x, y in zip(add(*bval), bg))
        cg = induced(aggregate(kval, [k*w], [bg], n, w), yy)
        ag = add(*gs)
        protect = protected(gs)
        proj = {lab2[lab[i]] for i in indices(protect)}
        first = {}
        for i in d:
            first[i] = union(slices(path_sets(h*r, n), i, i)
                             for r in range(1, n+1))
        second, actual = {}, {}
        # Include every cycle through the chosen point of length <= n.
        # On base steps include every realization on such a cycle.
        for i in dd:
            s = 0
            x = 0
            for r in range(1, n+1):
                pre, suf = prefixes(k*r, n), suffixes(k*r, n)
                if not pre[-1][i] >> i & 1:
                    continue
                for pos, cmd in enumerate(commands*r):
                    for j in indices(pre[pos][i]):
                        for t in indices(bval[cmd][j]):
                            if suf[pos+1][t] >> i & 1:
                                s |= 1 << j
                                if cmd < 3:
                                    x |= slices(bsteps[cmd], j, t)
            second[i] = s
            initial = union(first[j] for j in indices(s))
            actual[i] = initial | x
            assert not (actual[i] & protect) or i in proj
            stats["base adds"] += bool(x & ~initial)
            stats["all eligible"] += not bool(actual[i] & protect)
            stats["witness points"] += actual[i].bit_count()
        for i, j in product(dd, repeat=2):
            assert not has_arrow(ag, actual[i], actual[j]) or has_arrow(
                bg, second[i], second[j])
            assert not has_arrow(bg, second[i], second[j]) or cg[i] >> j & 1
            if not cg[i] >> j & 1:
                stats["missing"] += 1
            if not has_arrow(base_graph, second[i], second[j]) and has_arrow(
                    ag, actual[i], actual[j]):
                stats["base insufficient"] += 1

        # Test both projections even at low rank. The auxiliary labels are
        # the mutual classes inside X, regardless of cover or permutation.
        for y in range(1, 1 << n):
            if y & ~yy:
                continue
            s = union(second[i] for i in indices(y))
            x = union(actual[i] for i in indices(y))
            fx = join(*(induced(g, x) for g in h))
            ex = power(fx, p)
            assert not s & ~live(ex)
            chosen, _ = reps(ex, s)
            t = sum(1 << i for i in chosen)
            internal = [induced(join(*(induced(g, x) for g in z)), t)
                        for z in bases]
            extra = induced(bval[3], s)
            aux = internal+[extra]
            for a, b in zip(aux, bval):
                assert all(b[lab[i]] >> lab[j] & 1
                           for i in chosen for j in indices(a[i]))
            fake = power(join(*(aux[q] for q in commands)), p)
            assert not y & ~live(fake)
            assert all(not (fake[i] >> j & fake[j] >> i & 1)
                       for i, j in permutations(indices(y), 2))
            stats["projections"] += 1
            stats["spare labels"] += bool(t & ~s)
            stats["merged labels"] += len({lab[i] for i in chosen}) < len(chosen)
            stats["proper restrictions"] += x != full
            stats["proper covers"] += x != full and all(
                ag[i] & x == x for i in indices(x))
            # Try omitting all states visited only inside a base step.
            if t != s or x != s:
                before = union(first[i] for i in indices(s))
                if before == x:
                    continue
                bbad = [induced(join(*(induced(g, before) for g in z)), s)
                        for z in bases]+[extra]
                lost = y & ~live(power(join(*(bbad[q] for q in commands)), p))
                stats["lost by omission"] += bool(lost)
    print("Sample", n, count, dict(stats))


def edge_cases():
    # A two-state base step whose only realization leaves the first cycle.
    h, g = (3, 0), (0, 1)
    assert power(h, 6) == h
    assert join(h, g, h) == h
    assert join(h, g, g, h) == (0, 0)
    assert join(induced(h, 1), induced(g, 1), induced(h, 1)) == (0, 0)
    # Choose the 0,1 cycle via the swap, ignoring the path through 2.
    # On its two points the base includes two separate cyclic labels,
    # even though the full graph has only one class.
    a = (6, 1, 5)
    e = power(a, 6)
    ex = power(induced(a, 3), 6)
    assert e == (7, 7, 7) and ex == (1, 2, 0)
    d, lab = reps(e)
    dx, _ = reps(ex)
    assert len(d) == 1 and len(dx) == 2 and lab[0] == lab[1]
    # The true extra move has one edge on the one point, and the lifted
    # move is extended by zero to the second point.
    extra = restrict(e, d)
    assert extra == (1,) and restrict(induced(ex, 1), dx) == (1, 0)
    # Noninjectivity can be necessary in (3). First letter forces equal
    # masses at 0 and 1, second requires at least their sum at 2.
    gs = [(2, 1, 4), (4, 4, 3)]
    def test(seq):
        return all(any(all(g[i] >> j & 1 for i, j in zip(seq, order))
                       for order in permutations(seq)) for g in gs)
    assert not any(test(pi) for k in range(1, 4)
                   for pi in combinations_with_replacement(range(3), k))
    assert test((0, 1, 2, 2))
    print("Omission, merging and noninjective examples passed")


def reset():
    # Two letters and two states. Count probabilities with denominator
    # 16 for an outside word, and 384 for the replacement (length 5..7).
    v = [table(2, x) for x in range(16)]
    m = [[pack(mul(a, b), 2) for b in v] for a in v]
    witnesses = 0
    worst = 384
    for a, b in product(range(16), repeat=2):
        laws = [[9]]
        for k in range(1, 8):
            laws.append([m[g][h] for g in laws[-1] for h in (a, b)])
        at = [[sum((u >> j & 1) for u in words) for j in range(4)]
              for words in laws]
        out = [2*x+y for x, y in zip(at[2], at[3])]
        hit = [4*x+2*y+z for x, y, z in zip(at[5], at[6], at[7])]
        for s, x, y, t in product(range(2), repeat=4):
            q = out[2*s+x]*out[2*y+t]
            if ((a | b) >> (2*x+y) & 1) and q:
                # The exact expected number of splittings is
                # (out1/8)*(out2/8)/6. Compare to the second moment 20.
                h = hit[2*s+t]
                assert h > 0 and q*q <= 20*384*h
                witnesses += 1
                worst = min(worst, h)
    print("Reset witnesses", witnesses, "minimum hit", worst, "/384")


if __name__ == "__main__":
    edge_cases()
    reset()
    three_points()
    rng = Random(839570)
    for n, count in ((3, 900), (4, 750), (5, 550)):
        experiment(n, count, rng)
