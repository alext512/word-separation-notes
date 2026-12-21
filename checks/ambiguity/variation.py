"""Exact tests of the common word and its invariant spaces."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod
from random import Random

from relations import apply_col, bits, ident, mul, products, sc, table, transpose, ufa


def cycles(lengths):
    p = []
    for length in lengths:
        n = len(p)
        p.extend(1 << (n+(i+1) % length) for i in range(length))
    return tuple(p)


def powers(p):
    seq = [ident(len(p))]
    while (v := mul(seq[-1], p)) != seq[0]:
        seq.append(v)
    return seq


def det(a):
    rows = [list(row) for row in a]
    n = len(a)
    out = Q(1)
    for i in range(n):
        k = next((j for j in range(i, n) if rows[j][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            rows[i], rows[k] = rows[k], rows[i]
            out = -out
        out *= rows[i][i]
        for j in range(i+1, n):
            if rows[j][i]:
                t = rows[j][i]/rows[i][i]
                rows[j] = [x-t*y for x, y in zip(rows[j], rows[i])]
    return out


def cofactor(steps, D):
    n = len(steps[0])
    A = [[(i == j) - Q(sum(m[i] >> j & 1 for m in steps), len(steps))
          for j in range(n)] for i in range(n)]
    d = det(A)
    assert 0 <= d <= 1 and D % d.denominator == 0
    if d:
        return None
    for i in range(n):
        sub = A[:i]+A[i+1:]
        col = [(-1)**(i+j)*det([z[:j]+z[j+1:] for z in sub]) for j in range(n)]
        assert all(0 <= a <= n and D % a.denominator == 0 for a in col)
        if any(col):
            assert all(col)
            return tuple(int(D*a) for a in col)
    assert False


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def basis(vectors):
    # Fraction-free elimination. Sign-normalized, primitive rows.
    pivot = {}
    for z in vectors:
        for i in range(len(z)):
            if z[i] == 0:
                continue
            if i in pivot:
                u = pivot[i]
                z = tuple(u[i]*a-z[i]*b for a, b in zip(z, u))
            else:
                g = gcd(*z) * (-1 if z[i] < 0 else 1)
                pivot[i] = tuple(x//g for x in z)
                break
    return tuple(pivot[i] for i in sorted(pivot))


def killed(w, space):
    return all(not any(apply_col(w, v)) for v in space)


def flag(p, steps, r):
    active = basis(sub(apply_col(m, r), r) for m in steps)
    levels = []
    while active and (not levels or len(active) > len(levels[-1])):
        old = levels[-1] if levels else ()
        assert len(basis(active+tuple(apply_col(p, x) for x in active))) == len(active)
        levels.append(active)
        active = basis(active+tuple(apply_col(m, v) for v in active for m in steps))
    types = []
    for j, layer in enumerate(levels):
        extra = tuple(sub(apply_col(p, x), x) for x in layer)
        old = levels[j-1] if j else ()
        types.append(len(basis(old+extra)) > len(old))
    return levels, types


def layer_index(w, levels):
    return next((j for j, layer in enumerate(levels) if not killed(w, layer)), -1)


def check_transitions(w, bag):
    x = sum(1 << i for i, row in enumerate(w) if row)
    assert x
    for u in bag:
        for i in bits(x):
            out = sum((u[j] & x).bit_count() for j in bits(w[i]))
            assert out == 1


def exercise(p, b, d, t, detailed=True, exhaustive=True):
    n = len(p)
    assert sc(p, b) and ufa(p, b)
    bag = products(p, b)
    steps = [mul(k, b) for k in powers(p)]
    r = cofactor(steps, d)
    assert (r is None) == ((0,)*n in bag)
    if r is None:
        return None
    total = tuple(sum(row) for row in zip(*(apply_col(m, r) for m in steps)))
    assert total == tuple(len(steps)*v for v in r)
    assert min(r) > 0 and apply_col(p, r) == r
    levels, modified = flag(p, steps, r)
    assert sum(modified) <= t
    g = levels[-1] if levels else ()
    orbit = {apply_col(u, r) for u in bag}
    assert len(basis(tuple(sub(v, r) for v in orbit)+g)) == len(g)
    witness = None
    stats['complete'] += 1
    stats['layers', tuple('E' if z else 'F' for z in modified)] += 1
    for w in sorted(bag):
        j = layer_index(w, levels)
        if j < 0:
            assert len({apply_col(w, v) for v in orbit}) == 1
            if witness is None or exhaustive:
                check_transitions(w, bag)
                stats['restricted pairs'] += len(bag)
            if witness is None:
                witness = w
            stats['good words'] += 1
        elif detailed:
            before = apply_col(w, r)
            hits = 0
            jumps = 0
            for m in steps:
                after = mul(w, m)
                if j == 0:
                    hits += (apply_col(after, r) != before)
                else:
                    new = layer_index(after, levels)
                    assert new == -1 or new >= j-1
                    hits += (new == j-1)
                jumps += sum(y*y-x*x for x, y in zip(before, apply_col(after, r)))
            assert hits*(n+1) >= len(steps)
            assert modified[j] or hits == len(steps)
            assert jumps >= hits if j == 0 else jumps == 0
            stats['descent checks'] += 1
    assert witness is not None
    return g


def all_small():
    corpus = []
    for lengths in [(1,), (1, 1), (2,), (1, 1, 1), (1, 2), (3,),
                    (1, 1, 1, 1), (1, 1, 2), (2, 2), (1, 3)]:
        n = sum(lengths)
        p = cycles(lengths)
        count = Counter()
        for u in range(1 << (n*n)):
            b = table(n, u)
            if sc(p, b) and ufa(p, b):
                g = exercise(p, b, prod(lengths), sum(h != 1 for h in lengths))
                count['incomplete' if g is None else 'complete'] += 1
                corpus.append((p, b, g))
        print(lengths, sorted(count.items()))
    return corpus


def mixed(corpus):
    for s in (3, 5, 7):
        p = cycles((s, s))
        b = (1 << s,) + ((1 << s) | 1,)*(s-1) + (1,) + (0,)*(s-1)
        assert not ufa(p[:s]+ident(2*s)[s:], b)
        for c in (b, transpose(b)):
            gf = exercise(p, c, s*s, 2, exhaustive=s <= 3)
            corpus.append((p, c, gf))
    rng = Random(880113)
    for lengths in [(2, 1, 1, 1, 1), (2, 2, 2), (3, 3), (2, 3)]:
        p = cycles(lengths)
        choices = range(len(p))
        print('reverse choices at', lengths)
        for _ in range(8):
            while True:
                b = transpose(tuple(1 << rng.choice(choices) for i in choices))
                if sc(p, b):
                    break
            gf = exercise(p, b, prod(lengths), sum(x > 1 for x in lengths), exhaustive=False)
            corpus.append((p, b, gf))


def joint_marginals():
    # An extreme alternative three-prime distribution. The proof only
    # requires pairwise independence. This one has some missing exponents.
    q = 10
    signs = [(1, -1), (1, -1, 0), (1, -1, 1, -1, 0)]
    weights = [1+prod(v[k % len(v)] for v in signs) for k in range(30)]
    assert sum(weights) == 30 and 0 in weights
    for d in [6, 10, 15]:
        assert all(sum(weights[i::d]) == 30//d for i in range(d))
    tests = 0
    for values in product((-1, 1), repeat=q):
        for c in (-1, 0, 1):
            f = [c+values[i % 2]+values[2+i % 3]+values[5+i % 5] for i in range(30)]
            energy = sum(w*y*y for w, y in zip(weights, f))
            assert 30*max(y*y for y in f) <= (q+1)*energy
            tests += 1
    print('Pairwise only', tests, 'checks,', weights.count(0), 'absent residues')


def common_word(corpus):
    q = max(map(lambda obj: len(obj[0]), corpus))
    rng = Random(880114)
    word = []
    remaining = [(p, b, g, ident(len(p))) for p, b, g in corpus]
    while remaining:
        assert len(word) < 400
        a = sum(rng.randrange(i) for i in range(1, q*q+1))
        word.append(a)
        todo = []
        for p, b, g, x in remaining:
            orbit = powers(p)
            h = mul(mul(x, orbit[a % len(orbit)]), b)
            if (any(h) if g is None else not killed(h, g)):
                todo.append((p, b, g, h))
        remaining = todo
    print('Common word over', len(corpus), 'tables in', len(word), 'steps of total length',
          sum(word)+len(word), 'exponents', word)
    # A finite analogue of the reduction using a plain transformation
    # identity. First k and k+L powers of any map agree, k=q-1, L=lcm.
    period = lcm(*range(1, q+1))
    cache = {}
    for p, b, g in corpus:
        orbit = powers(p)
        w = ident(len(p))
        for a in word:
            w = mul(mul(w, orbit[a % len(orbit)]), b)
        assert not any(w) if g is None else killed(w, g)
        if g is not None:
            check_transitions(w, products(p, b))
        wp, wb = mul(w, p), mul(w, b)
        for t in (wp, wb):
            if t not in cache:
                h = ident(len(p))
                for _ in range(q-1):
                    h = mul(h, t)
                f, base, left = h, t, period
                while left:
                    if left % 2:
                        f = mul(f, base)
                    base = mul(base, base)
                    left //= 2
                cache[t] = h, f
        a, A = cache[wp]
        b0, B = cache[wb]
        assert mul(mul(A, b0), w) == mul(mul(a, B), w)
    print('Agreement after coding', len(cache), 'distinct coded maps, exponent', period)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    stats = Counter()
    joint_marginals()
    family = all_small()
    mixed(family)
    for k in sorted(stats, key=str):
        print(k, stats[k])
    common_word(family)
