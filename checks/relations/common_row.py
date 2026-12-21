"""Finite checks for the update by a single row. Python 3 standard library."""
from collections import Counter
from itertools import product
from random import Random

from inclusion import identity, mul
from routes import indices, join

rng = Random(485101)


def image(s, rows):
    return mul((s,), rows)[0]


def valid_path_bound(parts, good):
    n = len(parts[0])
    score = [int(good >> i & 1 == 0) for i in range(n)]
    for p in parts:
        nxt = [-100]*n
        for i, row in enumerate(p):
            for j in indices(row):
                nxt[j] = max(nxt[j], score[i]+(not (good >> j & 1)))
        score = nxt
    return max(score) <= 3


def check(parts, good, pre, s, letters, visible, stats):
    r = len(pre)
    assert all(not x & ~visible for x in pre)
    assert valid_path_bound(parts, good)
    v = join(*parts)
    labels = [join(v, s, a, pre) for a in letters]
    dfa = []
    for a in labels:
        action = [0]*r+[1 << r]
        for x in indices(visible):
            y = a[x]
            for p in [identity(r)] + parts:
                y = image(y, p)
                if (y & good).bit_count() > 1:
                    return False
            choices = [j for j in indices(a[x]) if v[j]]
            assert bool(choices) == bool(y)
            assert all(v[j] == y for j in choices)
            assert all(visible >> j & 1 for j in choices)
            action[x] = 1 << (rng.choice(choices) if choices else r)
        dfa.append(action)
    f = join(pre, v, s)
    stats['instances'] += 1
    stats['branching prefix'] += any(x.bit_count() > 1 for x in pre)
    stats['branching row'] += any(x.bit_count() > 1 for x in v)
    stats['multiple witnesses'] += any(
        sum(bool(v[j]) for j in indices(a[i])) > 1
        for a in labels for i in indices(visible))
    stats['invisible'] += visible != (1 << r)-1
    final = mul(v, s)+(0,)
    for k in range(6):
        for word in product(range(2), repeat=k):
            direct = f
            state = pre
            for b in word:
                direct = join(direct, letters[b], f)
                state = mul(state, dfa[b])
            assert mul(state, final) == direct
            stats['words'] += 1
    return True


def examples():
    # A two-element fibre over each of some base states. Alternate
    # collapsed and duplicated copies. All paths spend at most three
    # of the eight observations in non-base states.
    stats = Counter()
    for b in range(3, 10):
        for _ in range(50):
            extra = rng.randrange(1, b+1)
            owner = list(range(b)) + rng.sample(range(b), extra)
            n = len(owner)
            fibers = [sum(1 << j for j, i in enumerate(owner) if i == x)
                      for x in range(b)]
            def make(duplicate=False, partial=False):
                dst = list(range(b))
                rng.shuffle(dst)
                if partial and rng.randrange(3) == 1:
                    dst[rng.randrange(b)] = -1
                return tuple((fibers[dst[i]] if duplicate else 1 << dst[i])
                             if dst[i] >= 0 else 0 for i in owner)
            copies = rng.sample(range(1, 7), 1)
            parts = [make(i in copies, True) for i in range(1, 7)]+[make(True)]
            pre, s = make(True), make(True)
            visible = (1 << n)-1
            if rng.randrange(2):
                visible ^= 1 << (n-1)
                pre = tuple(x & visible for x in pre)
            assert check(parts, (1 << b)-1, pre, s, [make(True, True), make(True)],
                         visible, stats)
    print('all continuations', dict(stats))


def sharp():
    # Two distinct persistent trajectories, each bad exactly four
    # times, with at most one good endpoint on each tested prefix.
    f = (2, 1)
    parts = [f]*7
    a = 3
    for _ in range(8):
        assert (a & 1).bit_count() == 1
        a = image(a, f)
    v = join(*parts)
    assert not valid_path_bound(parts, 1)
    assert image(3, v) == 3 and 3 not in v
    print('four bad visits per path', v, image(3, v))


if __name__ == '__main__':
    examples()
    sharp()
