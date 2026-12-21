"""Exact margins and the short final substitution in Sections 8 and 10.

Use integers as complete relation tables, with cell (i,j) at bit n*i+j.
Precompute the full multiplication table independently of tables.py.
"""
from fractions import Fraction as Q
from itertools import product


def margins():
    eps = Q(1, 10**10)
    bias = Q(1, 10**12)
    deficiency = Q(2, 10**14)
    limit = Q(1, 10**7)
    assert Q(1, 1) + bias > (1 + Q(4, 10**20)) / (1 - deficiency)**2
    assert (1 + bias) * deficiency < bias
    assert eps + 3*bias < 2*eps
    assert 20*eps / limit == Q(1, 50)
    # First trim to the aligned rows and columns. Then intersect and cap.
    aligned = 1 - 2*limit - 2*deficiency
    assert aligned > Q(999999, 1000000)
    common = 2*aligned - (1 + limit)
    assert common > 1 - 3*Q(1, 10**6)
    retained = common - 2*limit/Q(2, 1000) - limit
    assert retained > Q(999, 1000)
    # The only variable term, -1/(2B), is increasing for B >= 1.02.
    gain = Q(3, 2)*Q(999, 1000) - Q(1002, 1000) - Q(1, 2)/Q(102, 100)
    assert gain == Q(643, 102000)
    assert Q(999, 1000) + gain > 1 + limit
    assert Q(2, 3)*(1 - 2*(deficiency + Q(1, 4))) > Q(1, 4)
    print("Shortcut margin", gain, "retained fraction at least", retained)


def check(n, period):
    w = 4*n*n
    assert period > 2*w and all(period % i == 0 for i in range(1, n+1))
    space = range(1 << (n*n))
    diag = sum(1 << ((n+1)*i) for i in range(n))
    mask = (1 << n) - 1
    # Images of all sets under all right factors.
    actions = []
    for b in space:
        image = [0]
        for j in range(n):
            row = (b >> (j*n)) & mask
            image += [p | row for p in image]
        actions.append(image)
    mul = []
    for a in space:
        rows = [(a >> (i*n)) & mask for i in range(n)]
        mul.append([sum(image[s] << (n*i) for i, s in enumerate(rows))
                    for image in actions])
    for a in space:
        assert mul[a][diag] == mul[diag][a] == a

    powers = []
    for a in space:
        seq = [diag]
        for _ in range(w + period):
            seq.append(mul[seq[-1]][a])
        assert seq[w] == seq[w+period]
        powers.append(seq)

    counted = 0
    for a, b in product(space, repeat=2):
        if powers[a & b][period] & diag != diag:
            continue
        counted += 1
        x, y = powers[a], powers[b]
        assert mul[x[w+1]][y[w]] == mul[x[w]][y[w+1]]
        left = mul[mul[x[w+1]][y[w]]][x[w]]
        middle = mul[mul[x[w]][y[w+1]]][x[w]]
        right = mul[mul[x[w]][y[w]]][x[w+1]]
        assert left == middle == right
    print("States", n, "tables", len(space)**2, "with common walks", counted)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    margins()
    for size, p in ((1, 9), (2, 34), (3, 78)):
        check(size, p)
