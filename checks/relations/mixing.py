"""Parts of the finite tests for order restriction and stable powers."""
from math import lcm
from inclusion import power, mul


def indices(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a -= b


def trans(f, n=None):
    if n is None:
        n = len(f)
    c = [0] * n
    for i, row in enumerate(f):
        for j in indices(row):
            c[j] |= 1 << i
    return tuple(c)


def restrict(f, a):
    return tuple(sum(((f[i] >> j) & 1) << q for q, j in enumerate(a))
                 for i in a)


def mass(f):
    return sum(map(int.bit_count, f))


def stable(f, w):
    n = len(f)
    p = lcm(*range(1, n+1))*(2*w+1)
    e = power(f, p)
    a = []
    for i in range(n):
        if e[i] >> i & 1 and not any(
                (e[i] >> j & e[j] >> i) & 1 for j in a):
            a.append(i)
    mask = sum(1 << i for i in a)
    assert mul(tuple(x & mask for x in e), e) == e
    fw = power(f, w)
    s, j = restrict(e, a), restrict(fw, a)
    assert sorted(trans(s)) == sorted(trans(j))
    assert mul(e, fw) == mul(fw, e) == fw
    if a:
        assert min(row.bit_count() for row in f if row) <= n-len(a)+1
    return a, s, fw


def posets(n):
    # Add a new least-index point with any upward-closed successor set.
    if not n:
        yield ()
        return
    for p in posets(n-1):
        for s in range(1 << (n-1)):
            if all(p[i] & ~s == 0 for i in indices(s)):
                yield (1 | (s << 1),) + tuple(x << 1 for x in p)
