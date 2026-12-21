"""Synchronized erasers, independent bit readings, and deterministic returns."""
from collections import Counter
from hashlib import sha256
from functools import lru_cache
from itertools import combinations, groupby, product
from sys import argv
from math import gcd

from column import Table


def opposite(w):
    return w.translate(bytes.maketrans(b'01', b'10'))


def wait(w, q):
    out = bytearray()
    h = 0
    for bit, run in groupby(w):
        s = len(bytes(run))
        if bit == 49:
            h += s
            padding = -((h-h%6)//6) % q * 6
            h += padding
            s += padding
            assert h % q == h % 6
        else:
            assert h % q < 6
        out.extend(bytes([bit])*s)
    assert h % q == h % 6 == 0
    return bytes(out)


def helper(q, weight):
    y = 85
    if weight > q-7:
        y |= 7 << 8
    return y | (((1 << (weight-y.bit_count()))-1) << 11)


def build(tab, limit):
    q = tab.q
    tab.trees = {}
    z = 1 << 11
    # Visit a family at each weight without retaining the scaled words.
    filt = b''.join(tab.local(i) for t in (0, 1)
                    for i in reversed(range(t, q-3, 2))) + tab.local(2)
    assert tab.apply(tab.all, filt) == 1
    y = next(i for i in range(q) if tab.apply(1 << i, filt))
    v = tab.all ^ sum(1 << i for i in range(3, 14, 2))
    tail = tab.grow(y, v, True)[::-1] + filt + tab.turn(11)
    x = 21 | (((1 << (q-9))-1) << 6)
    buf = tab.grow(11, x)
    segs, targets = [], []
    for weight in range(q-6, 5, -1):
        aux = helper(q, weight)
        assert aux.bit_count() == weight and aux <= tab.all
        assert tab.apply(aux, b'1') == aux
        assert tab.apply(tab.all ^ aux, b'1', True) == tab.all ^ aux
        # The hubs in Table.goto use the entire circular family.
        tab.goto(x, tab.step(x, 48))
        members = sorted(tab.trees[False, weight])
        if limit and len(members) > limit:
            members = [members[i*(len(members)-1)//(limit-1)] for i in range(limit)]
        for t in members:
            pre = buf + tab.goto(x, t) + tab.goto(t, aux)
            post = tab.goto(aux, t)
            a = 6 - (pre.count(49) + post.count(49)) % 6
            segs.append(wait(pre + b'1'*a + post, q))
            targets.append(t)
            x, buf = t, b''
        if weight > 6:
            t = 21 | 64 | (((1 << (weight-4))-1) << 10)
            buf = tab.goto(x, t) + tab.local(6)
            x = t ^ 64
    buf += tab.goto(x, sum(1 << i for i in range(0, 12, 2)))
    buf += b''.join(tab.local(i) for i in reversed(range(0, 12, 2))) + tail
    segs.append(wait(buf + b'1'*(-buf.count(49) % 6), q))
    return segs, targets


def check(q, limit=6):
    tab = Table(q)
    segs, ts = build(tab, limit)
    m = len(ts)
    assert len(set(ts)) == m and m > q
    assert all(x.bit_count() >= y.bit_count() for x, y in zip(ts, ts[1:]))
    digest = sha256()
    z = 1 << 11
    x = z
    counts = [0, 0]
    prev = {}
    pair = None
    for i, seg in enumerate(segs):
        digest.update(seg)
        x = tab.apply(x, seg)
        assert x == (ts[i] if i < m else 0)
        assert tab.apply(z, opposite(seg)) == z
        counts[0] += seg.count(48)
        counts[1] += seg.count(49)
        assert counts[1] % q == 0
        if i < m:
            a = counts[0] % q
            if a in prev and pair is None:
                j, old0, old1 = prev[a]
                pair = j, i+1, counts[0]-old0, counts[1]-old1
            prev[a] = i+1, *counts

    # Preimages of z and of every other output taken together. All
    # shortcuts are then determined, even for the full circular family.
    yes, no = z, tab.all ^ z
    for i in reversed(range(1, m+1)):
        yes = tab.apply(yes, reversed(segs[i]), True)
        no = tab.apply(no, reversed(segs[i]), True)
        assert not no
        assert yes == tab.all ^ ts[i-1]
        if limit:
            assert all(y & yes for y in ts[:i-1])
    j, i, a, b = pair
    assert not a%q and not b%q
    print('eraser', q, 'gcd', gcd(q, 6), 'cuts', m, 'deletions',
          m*(m-1)//2, 'bits', sum(counts), 'restore', pair, digest.hexdigest())
    if limit:
        word = b''.join(segs)
        g = b'0'*a+b'1'*b+b''.join(segs[:j]+segs[i:])
        assert len(g) == len(word) and g.count(49) == word.count(49)
        assert tab.apply(z, g) == tab.apply(z, opposite(g)) == z
        return tab, segs, g


def combined(tab, segments, g):
    q = tab.q
    b = b''.join(segments)
    # Use four selected cuts, grouping segments for deterministic reading.
    j = len(segments)-1
    cuts = [0, 1, 3, j-5, j, j+1]
    chunks = [b''.join(segments[a:c]) for a, c in zip(cuts, cuts[1:])]
    h = [g] + [b''.join(chunks[:a]+chunks[c:])
               for a, c in combinations(range(1, 5), 2)]
    h += list(map(opposite, h))

    # Hash-cons all repeated substrings in a straight-line expression.
    # No hashing shortcut to equality is used. Nodes 0,1 are the letters.
    nodes, index = [], {}
    @lru_cache(None)
    def compile_word(word):
        if len(word) == 1:
            return word[0]-48
        p = 1 << ((len(word)-1).bit_length()-1)
        pair = compile_word(word[:p]), compile_word(word[p:])
        if pair not in index:
            index[pair] = len(nodes)+2
            nodes.append(pair)
        return index[pair]

    keys = [compile_word(w) for w in h+[b, opposite(b)]]
    maps = list(product(range(3), repeat=3))
    mult = [[maps.index(tuple(r[i] for i in l)) for r in maps] for l in maps]
    mid = maps.index((0, 1, 2))
    ts, ret = [], []

    def prod(xs):
        a = mid
        for c in xs:
            a = mult[a][c]
        return a

    for a0, a1 in product(range(27), repeat=2):
        vs = [a0, a1]
        for x, y in nodes:
            vs.append(mult[vs[x]][vs[y]])
        acts = [vs[t] for t in keys]
        ts.append(acts)
        # Obtain minimum image over the silent letters. If the running
        # return already attains it no new suffix is required.
        reps = {mid: []}
        queue = [mid]
        for a in queue:
            for i, t in enumerate(acts[:-2]):
                c = mult[a][t]
                if c not in reps:
                    reps[c] = reps[a]+[i]
                    queue.append(c)
        rank = lambda i: len(set(maps[i]))
        p = min(queue, key=rank)
        if rank(prod(acts[a] for a in ret)) > rank(p):
            ret.extend(reps[p])
    assert len(ts) == 729
    stats = Counter()
    for acts in ts:
        e = prod(acts[i] for i in ret)
        image = set(maps[e])
        stats[len(image)] += 1
        for a in acts:
            assert {maps[mult[a][e]][i] for i in image} == image
        left = [e]+[acts[0], e]*6+[acts[-1], e]*6
        right = [e]+[acts[-2], e]*6+[acts[len(h)//2], e]*6
        assert prod(left) == prod(right) == e
        stats['nontrivial'] += mult[e][acts[-2]] != e
        stats['restore by power'] += any(mult[e][mult[a][e]] != e for a in acts[-2:])

    e = b''.join(h[i] for i in ret)
    u = e+(g+e)*6+(opposite(b)+e)*6
    v = e+(b+e)*6+(opposite(g)+e)*6
    assert u != v and len(u) == len(v) and u.count(49) == v.count(49)
    root = 1 << 11
    for bit, w in enumerate((u, v)):
        x = tab.apply(root, w)
        y = tab.apply(root, opposite(w))
        for t in range(q):
            assert x == (0 if bit else 1 << ((11+t) % q))
            assert y == (root if bit else 0)
            x, y = tab.step(x, 48), tab.step(y, 49)
    print('degree 3', 'nodes', len(nodes), 'return', ret, 'ranks', dict(stats),
          'length', len(u), 'ones', u.count(49), sha256(u).hexdigest(),
          sha256(v).hexdigest())


def segments_only():
    stats = Counter()
    for q in range(17, 26):
        t = Table(q)
        for w in range(6, q-5):
            y = helper(q, w)
            assert t.apply(y, b'1') == y and y.bit_count() == w
            assert t.apply(t.all ^ y, b'1', True) == t.all ^ y
        for a, b in product(range(1, 32), repeat=2):
            c = 6 - (a+b) % 6
            raw = b'1'*a+b'0'*5+b'1'*b+b'0'*7+b'1'*c
            scaled = wait(raw, q)
            for i in range(q):
                assert t.apply(1 << i, scaled) == t.apply(1 << i, raw)
            assert t.apply(1 << 11, opposite(scaled)) == 1 << 11
            stats[gcd(q,6)] += 1
    print('segments', dict(stats))


if __name__ == '__main__':
    check(17)
    combined(*check(18))
    segments_only()
    if '--full' in argv:
        check(17, 0)
