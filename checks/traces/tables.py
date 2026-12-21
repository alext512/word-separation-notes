"""Boolean rows as bit sets. Products read from left to right."""
from functools import reduce
from operator import or_


def identity(n):
    return tuple(1 << i for i in range(n))


def mul(x, y):
    table = {0: 0}

    def image(a):
        if a not in table:
            bit = a & -a
            table[a] = image(a ^ bit) | y[bit.bit_length() - 1]
        return table[a]

    return tuple(image(row) for row in x)


def power(x, k):
    y = identity(len(x))
    while k:
        if k & 1:
            y = mul(y, x)
        x = mul(x, x)
        k //= 2
    return y


def table(n, mask):
    return tuple((mask >> (i*n)) & ((1 << n) - 1) for i in range(n))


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


def union(rows):
    return reduce(or_, rows, 0)


def join(*words):
    return reduce(mul, words)


def add(*tables):
    return tuple(map(union, zip(*tables)))
