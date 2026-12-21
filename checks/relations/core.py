"""Finite checks of the restricted count and the three boundaries. Python 3 standard library."""
from collections import Counter
from itertools import permutations, product
from random import Random

from inclusion import identity, mul, power
from mixing import indices, mass, posets, restrict, trans
from routes import add, join, match, union

rng = Random(83913)


def induced_order():
    # Build true permuted orders with long shifts, one outside point set C.
    stats = Counter()
    r = 8
    for order in posets(5):
        for period in (2, 3):
            s = tuple(order)+(32, 64, 128)
            pi = tuple(range(5))+((6, 5, 7) if period == 2 else (6, 7, 5))
            f = mul(s, tuple(1 << x for x in pi))
            assert power(f, period) == s
            for z in range(10):
                w = tuple(rng.randrange(1 << r) if rng.random() < 0.3 else
                          1 << rng.randrange(r) for _ in range(r))
                core = set(rng.sample(range(r), 6))
                j = sorted(i for i in core if pi[i] in core)
                sj = restrict(s, j)
                ss = [x.bit_count() for x in sj]
                pp = [x.bit_count() for x in trans(sj)]
                if len(j) != len(core):
                    stats['asymmetric'] += 1
                for ii, i in enumerate(j):
                    for ll, l in enumerate(j):
                        assert (f[i] >> pi[l]) & 1 == (sj[ii] >> ll) & 1
                mask = sum(1 << i for i in core)
                for orientation in (0, 1):
                    a, b = (j, [pi[i] for i in j]) if not orientation else (
                        [pi[i] for i in j], j)
                    u, v, counts = (f, w, ss) if not orientation else (
                        trans(f), trans(w), pp)
                    tail = mul(v, u)
                    end = mul(u, tail)
                    m = match(tail)
                    for k, x in enumerate(a):
                        # Count only the transported entries ending in C.
                        y = b[k]
                        keep = sum(m[t] in core for t in b if u[x] >> t & 1)
                        assert u[x] >> y & 1
                        addends = [max(0, counts[l]-counts[k])
                                   for l, t in enumerate(a) if v[y] >> t & 1]
                        gain = max(addends, default=0)
                        assert (end[x] & mask).bit_count() >= gain + keep
                        stats['gains'] += gain > 0
                        stats['lost and gained'] += gain > 0 and keep < counts[k]
                        stats['summands'] += 1
                # Charge loss to the degree in C x C only.
                u, v = w, tuple(rng.randrange(256) for _ in range(r))
                d = max(match(u).count(-1), match(v).count(-1))
                core_order = sorted(core)
                deg = max((x & mask).bit_count() for g in (f, trans(f))
                          for i, x in enumerate(g) if i in core)
                assert mass(restrict(join(u, f, v), core_order)) >= (
                    mass(restrict(f, core_order))-2*(d+r-len(core))*deg)
                stats['double-sided'] += 1
    print('induced order', dict(stats))


def score_test():
    stats = Counter()
    for r in (6, 7, 10, 12):
        for t in range(50):
            core = set(rng.sample(range(r), r-2))
            x = rng.randrange(r)
            size = rng.randint(2, r-1)
            endpoints = rng.sample(range(r), size)
            q = list(identity(r))
            q[x] = sum(1 << j for j in endpoints)
            q = tuple(q)
            def w():
                v = list(range(r))
                rng.shuffle(v)
                a = [1 << j for j in v]
                a[rng.randrange(r)] |= 1 << x
                if rng.randrange(3) == 1:
                    a[rng.randrange(r)] = 0
                return tuple(a)
            for _ in range(80):
                blocks = [(w(), w()) for _ in range(4)]
                parts = [join(u, q, v) for u, v in blocks]
                full = join(*parts)
                seen = set()
                score = 0
                for j, (u, v) in enumerate(blocks):
                    p = join(identity(r), *parts[:j])
                    s = join(identity(r), *parts[j+1:])
                    prefix, after, suffix = match(p), match(v), match(s)
                    candidates = {i for i in core if prefix[i] >= 0
                                  and u[prefix[i]] >> x & 1}
                    fresh = candidates - seen
                    seen |= candidates
                    image = [suffix[after[y]] for y in endpoints
                             if after[y] >= 0 and suffix[after[y]] in core]
                    assert len(set(image)) == len(image)
                    for i in fresh:
                        assert all(full[i] >> y & 1 for y in image)
                    score += len(fresh)*max(0, len(image)-1)
                    stats['multiple branches'] += bool(fresh) and len(image) >= 3
                    stats['simultaneous'] += len(fresh) >= 2 and len(image) >= 3
                g = restrict(full, sorted(core))
                stats['score'] += score
                assert mass(g) >= sum(bool(a) for a in g) + score
                stats['trials'] += 1
    print('several branches', dict(stats))


def image(s, v):
    return union(v[i] for i in indices(s))


def cuts():
    # One good point, two exceptional. Full enumeration, including
    # empty paths, obstructions to reconstruction and missing roles.
    stats = Counter()
    witnesses = {}
    for u in product(range(8), repeat=3):
        data = [(x, image(x, u)) for x in range(8)]
        for v in product(range(8), repeat=3):
            guard = image(image(6, u) & 6, v) & 6
            count = 0
            for x, y in data:
                z = image(y, v)
                follows = (image(image(x & 1, u), v), image(y & 1, v), z & 1)
                if z != union(follows):
                    assert guard
                    count += 1
                if not guard:
                    stats['reconstructed'] += 1
                    for j in range(3):
                        if z != union(follows[:j]+follows[j+1:]):
                            stats['needs '+str(j)] += 1
                            witnesses.setdefault(j, (u, v, x, z))
            stats['unguarded failures'] += count
            stats['unguarded but always recoverable'] += bool(guard) and not count
            stats['first section admits B-B'] += not guard and bool(image(6, u) & 6)
    assert len(witnesses) == 3
    print('three recorded points', dict(stats))
    print('omission examples', witnesses)


def two_ends():
    stats = Counter()
    for r in range(2, 8):
        for p in permutations(range(r)):
            for mask in range(1, (1 << r)-1):
                lost = sum(not (mask >> i & 1 and mask >> j & 1)
                           for i, j in enumerate(p))
                outside = r-mask.bit_count()
                assert lost <= 2*outside
                stats['cases'] += 1
                stats['both needed'] += lost > outside
                stats['tight'] += lost == 2*outside
    # r-d edges, 20d omitted points, d=1. Lose 20 edges at each end.
    # This tests the counting implication independently of the rank regime.
    r, d = 64, 1
    f = tuple((1 << (i+20 if i < 20 else i-20 if i < 40 else i))
              if i != 63 else 0 for i in range(r))
    assert match(f).count(-1) == d
    assert mass(restrict(f, list(range(20, r)))) == r-41*d < r-21*d
    print('two ends', dict(stats), 'restricted', r-41*d)


def terminal_law():
    stats = Counter()
    for r in (11, 23, 37, 89):
        size = round(r**0.5)
        for t in range(8):
            # Two independent shifts plus a second path only while
            # leaving a distinguished vertex. Every entry has probability <= 2/r.
            special = rng.randrange(r)
            choices = []
            for j in range(r):
                f = [1 << ((i+j) % r) for i in range(r)]
                f[special] |= 1 << ((special-j) % r)
                choices.append(tuple(f))
            bad = sum(1 << i for i in rng.sample(range(r), size))
            middles = [image(bad, f) & bad for f in choices]
            first = sum(bool(x) for x in middles)
            count = sum(bool(image(x, g) & bad) for x in middles for g in choices)
            assert count <= size**3*4
            stats['one section failures'] += r*first
            stats['two section failures'] += count
            stats['trials'] += r*r
    print('independent section law', dict(stats))


if __name__ == '__main__':
    induced_order()
    score_test()
    cuts()
    two_ends()
    terminal_law()
