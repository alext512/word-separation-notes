"""Finite relations as tuples of bit masks."""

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
