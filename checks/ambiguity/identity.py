"""Evaluate both successive lifts of the transformation identity.

Enumerate all binary tables through three states and keep those with
endpoint uniqueness inside each component. Compute Boolean products on
the entire table, including arrows joining components.
"""
from functools import lru_cache
from itertools import product
from random import Random


def points(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def identity(n):
    return tuple(1 << i for i in range(n))


class Collision(Exception):
    pass


@lru_cache(maxsize=16384)
def image(s, b):
    u = 0
    for i in points(s):
        if u & b[i]:
            raise Collision
        u |= b[i]
    return u


def mul(a, b):
    return tuple(image(row, b) for row in a)


def monoid(p, b):
    todo = [identity(len(p))]
    seen = set(todo)
    try:
        for a in todo:
            for c in (p, b):
                u = mul(a, c)
                if u not in seen:
                    todo.append(u)
                    seen.add(u)
    except Collision:
        return None
    return seen


Q, LAMBDA, EXPONENT = 3, 4, 6
rng = Random(4701)
# One fixed sample, using a larger sampling range than necessary.
DRAWS = [sum(rng.randrange(d) for d in range(1, 101)) for _ in range(96)]


def restrict(a, c):
    return tuple(sum(((a[i] >> k) & 1) << j for j, k in enumerate(c)) for i in c)


@lru_cache(maxsize=16384)
def unique(a, b):
    return monoid(a, b) is not None


def components(a, b):
    n = len(a)
    r = [x | y | (1 << i) for i, (x, y) in enumerate(zip(a, b))]
    for j in range(n):
        for i in range(n):
            if r[i] & (1 << j):
                r[i] |= r[j]
    avail = (1 << n)-1
    count = 0
    while avail:
        i = next(points(avail))
        c = [j for j in points(r[i]) if r[j] >> i & 1]
        if not unique(restrict(a, c), restrict(b, c)):
            return 0
        count += 1
        avail ^= sum(1 << j for j in c)
    return count


@lru_cache(maxsize=65536)
def boolean(a, b):
    rows = []
    for r in a:
        y = 0
        for i in points(r):
            y |= b[i]
        rows.append(y)
    return tuple(rows)


def word(*letters):
    z = letters[0]
    for u in letters[1:]:
        z = boolean(z, u)
    return z


@lru_cache(maxsize=65536)
def power(a, k):
    h = identity(len(a))
    while k:
        if k & 1:
            h = boolean(h, a)
        a = boolean(a, a)
        k //= 2
    return h


@lru_cache(maxsize=16384)
def lift(x, y):
    c = power(x, 2*Q+1)
    d = word(power(x, Q), y, power(x, Q))
    left, right = power(c, Q*Q), power(d, Q*Q)
    return word(left, c, right), word(left, d, right)


@lru_cache(maxsize=16384)
def inner(p, b):
    w = identity(len(p))
    for k in DRAWS:
        h = power(p, k)
        w = word(w, h, b)
    # Each function has entered its cycles by Q-1. Balance by xy versus yx.
    s, t = boolean(w, p), boolean(w, b)
    x = word(power(s, Q-1+EXPONENT), power(t, Q-1))
    y = word(power(s, Q-1), power(t, Q-1+EXPONENT))
    return lift(word(x, y, w), word(y, x, w))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n in range(1, Q+1):
        checked, multiple, ambiguous = 0, 0, 0
        for a, b in product(product(range(1 << n), repeat=n), repeat=2):
            k = components(a, b)
            if not k:
                continue
            checked += 1
            if k > 1:
                multiple += 1
                ambiguous += not unique(a, b)
            pad = power(a, LAMBDA)
            x, y = inner(pad, word(pad, b, pad))
            u, v = lift(word(pad, x, pad), word(pad, y, pad))
            assert u == v
            assert boolean(u, a) == boolean(v, a)
        print('degree', n, 'eligible', checked, 'several components', multiple,
              'ambiguous between endpoints', ambiguous)
