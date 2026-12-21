"""Check independent products, cycle alignments and shortcuts in finite orders."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from random import Random

from tables import identity, mul, power, table
from tables import indices, join, mass, trans

rng = Random(229753)


def alignments():
    n = 3
    mats = tuple(table(n, j) for j in range(512))
    stats = Counter()
    plans = {}
    for p in mats:
        p2 = mul(p, p)
        e = power(p, 6)
        assert e == mul(e, e)
        d = []
        for i in range(n):
            if e[i] >> i & 1 and not any(
                    e[i] & (1 << j) and e[j] & (1 << i) for j in d):
                d.append(i)
        if not d:
            continue
        vals = [tuple(z for z in indices(p[i]) if z == i or
                      (p[z] | p2[z]) >> i & 1) for i in d]
        assert all(vals)
        plans[p] = []
        for z in product(*vals):
            assert len(set(z)) == len(z)
            for i, a in enumerate(d):
                for j, b in enumerate(d):
                    assert not (p[a] >> z[j] & 1) or e[a] >> b & 1
            plans[p].append((tuple(d), z))
    cols = {v: trans(v) for v in mats}
    for u in mats:
        for v in mats:
            p = mul(u, v)
            for d, z in plans.get(p, ()):
                middle = [u[i] & cols[v][j] for i, j in zip(d, z)]
                occupied = 0
                for a in middle:
                    assert a and not (occupied & a)
                    occupied |= a
                stats["cycle choices"] += 1
                stats["shifted"] += z != d
                stats["several midpoints"] += occupied.bit_count() > len(d)
                for y in product(*(indices(x) for x in middle)):
                    # The intersection on relabelled states has all loops.
                    # Its square maps into the unrestricted direct product.
                    def sub(f, rows, columns):
                        return tuple(sum((f[i] >> j & 1) << q
                                         for q, j in enumerate(columns))
                                     for i in rows)
                    a = sub(u, d, y)
                    b = sub(v, y, z)
                    c = tuple(x & v0 for x, v0 in zip(a, b))
                    assert all(c[i] >> i & 1 for i in range(len(d)))
                    c2 = mul(c, c)
                    out = sub(p, d, z)
                    assert all(not x & ~y0 for x, y0 in zip(c2, out))
                    stats["realizations"] += 1
                    stats["gain"] += c != c2
    print("Align", dict(stats))


def triangles():
    stats = Counter()
    for t in range(1, 7):
        slots = [(i, j) for i in range(t) for j in range(i+1, t)]
        for mask in range(1 << len(slots)):
            f = list(identity(t))
            for i in indices(mask):
                x, y = slots[i]
                f[x] |= 1 << y
            h = mask.bit_count()
            delta = max(x.bit_count()-1 for x in f+list(trans(f)))
            gain = mass(mul(f, f))-t-h
            assert 2*gain >= 3*h-2*delta*t
            stats["all"] += 1
            stats["positive estimate"] += 3*h > 2*delta*t
            stats["positive gain"] += gain > 0
    print("Triangles", dict(stats))


def equivalent_rows(a):
    # Minimum number of arbitrary generators for unions of the rows.
    # Up through 4 columns we can precompute the exact answer.
    labels = range(1 << a)
    ans = {}
    for m in range(a+1):
        for basis in combinations_with_replacement(labels, m):
            have = {0}
            for x in basis:
                have.update([i | x for i in have])
            for s in combinations_with_replacement(sorted(have), a):
                ans.setdefault(s, m)
    return ans


def averages():
    stats = Counter()
    for r in range(2, 5):
        ranks = equivalent_rows(r)
        ps = tuple(permutations(range(r)))
        for q, rank in ranks.items():
            w = mass(q)
            if not w:
                continue
            # Uniform independent row and column shuffles on each draw.
            # Only the middle permutation affects the product's weight.
            mean = sum(mass(mul(q, [q[i] for i in p])) for p in ps)
            mean = Fraction(mean, len(ps))
            b = Fraction(w, r)
            for x in (q, trans(q)):
                excess = sum(max(0, i.bit_count()-b) for i in x)
                assert mean >= w + excess - 2*(r-rank)*b
                stats["mean comparisons"] += 1
            if rank == r and w > r:
                stats["full rank branching"] += 1
                assert mean >= w * Fraction(101, 100)
    print("Averages", dict(stats))


def dependent():
    stats = Counter()
    for n in range(2, 7):
        q = list(identity(n))
        q[0] |= 2
        q = tuple(q)
        # Uniform U,V marginals separately.  Couple the two middle
        # permutations. Each product becomes a conjugate of q^2=q.
        for _ in range(400):
            sigmas = [tuple(rng.sample(identity(n), n)) for _ in range(2)]
            a, b = sigmas
            u, v = join(a, q, b), join(trans(b), q, trans(a))
            t = mul(u, v)
            assert mass(u) == mass(v) == mass(t) == n+1
            assert mul(t, t) == t
            assert join(trans(a), t, a) == q
            stats["equal counts"] += 1
    print("Correlated", dict(stats))


if __name__ == "__main__":
    triangles()
    averages()
    dependent()
    alignments()
