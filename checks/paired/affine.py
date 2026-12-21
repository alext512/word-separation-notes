"""Nested eraser, finite contours of the affine tests. No external files."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from random import Random

from delays import Delay
from two_returns import Machine
from twins import wait, opposite, helper


def normalized(w, q):
    return wait(w + b'1' * (-w.count(49) % 6), q)


class Outer(Delay):
    def __init__(self):
        # Merge a single potential auxiliary point. No wait.
        super().__init__(30, 2)
        self.triples.append(Machine.generate(self, True))

    def goto(self, start, target, back=False):
        if start == target:
            return b''
        mask = 42 if back else 21

        def outside(x):
            j = next(i for i in range(self.q-5) if (x >> i) & 63 == mask)
            return j, [i for i in range(self.q) if x >> i & 1 and not j <= i < j+6]

        a, b = outside(start)
        c, d = outside(target)
        assert len(b) == len(d)
        w = Machine.assign(self, dict(zip(b, d)), a, c, back)
        assert self.apply(start, w, back) == target
        return w

    def eraser(self):
        q = self.q
        filt = b''.join(self.local(i) for t in (0,1)
                        for i in reversed(range(t, q-3, 2))) + self.local(2)
        assert self.apply(self.all, filt) == 1
        y = next(i for i in range(q) if self.apply(1 << i, filt))
        v = self.all ^ sum(1 << i for i in range(3,14,2))
        tail = self.grow(y, v, True)[::-1] + filt + self.turn(11)
        sets = [21 | (1 << i) | 256 | 1024 for i in (6, 12, 14, 16)]
        x = sets[0]
        buf = self.grow(11, x)
        segs = []
        aux = helper(q, 6)
        for t in sets:
            a = buf + self.goto(x,t)+self.goto(t,aux)
            b = self.goto(aux,t)
            segs.append(wait(a+b'1'*(6-(a.count(49)+b.count(49))%6)+b, q))
            x, buf = t, b''
        last = self.goto(x, sets[0])
        last += b''.join(self.local(i) for i in reversed(range(0,12,2))) + tail
        segs.append(normalized(last,q))
        z = 1 << 11
        x = z
        for w, v in zip(segs, sets):
            x = self.apply(x,w)
            assert x == v
        assert all(self.apply(z,opposite(w)) == z for w in segs)
        c = b''.join(segs)
        assert self.apply(z,c) == 0 and self.apply(2*z,c) == z
        short = [b''.join(segs[:i]+segs[j:]) for i,j in combinations(range(1,5),2)]
        for w in short:
            assert self.apply(z,w) == self.apply(z,opposite(w)) == z
        return c, short

    def instructions(self, inner):
        q, k = self.q, inner.q
        move = lambda pairs: Machine.assign(self, pairs, 0, 0)
        z = 1 << 11
        site = lambda v: v+12
        first = normalized(move({11:8})+self.local(6)+move({6:11, 8:site(inner.a)}),q)
        assert self.apply(z,first) == z | (1 << site(inner.a))
        items = list(map(site,range(k)))
        rot = move({11:11, **dict(zip(items, items[1:]+items[:1]))})
        sigma = {i: i for i in items}
        for a,b in [(0,6),(6,0),(1,7),(7,1),(8,9),(9,10),(10,8)]:
            sigma[site(a)] = site(b)
        other = self.local(site(2)) + move({11:11, **sigma})
        code = [normalized(w,q) for w in (rot, other)]
        for j,w in enumerate(code):
            assert self.apply(z,w) == z
            for i in range(k):
                assert self.apply(1 << site(i),w) == inner.step(1 << i,48+j) << 12
        last = b''
        active = set(items)
        for h in items:
            if h == site(inner.a):
                continue
            active.remove(h)
            last += move({11:11, h:6, **{i:i for i in active}})+self.local(6)
        last += move({11:11, site(inner.a):12})
        last = normalized(last,q)
        assert self.apply(z,last) == z
        assert self.apply(((1 << k)-1) << 12, last) == 2*z
        for i in range(k):
            assert self.apply(1 << site(i),last) == (2*z if i == inner.a else 0)
        for w in (first,*code,last):
            assert self.apply(z, opposite(w)) == z
        return first, code, last


def inner_blocks(inner):
    # The same two concrete returns as in checks/two_returns.py.
    c, cuts = inner.eraser(small=True)
    t, u, i, j = inner.instructions()
    d = next(c[:a]+c[b:] for a,b in combinations(cuts,2))
    f = i+d+j
    e = t+t+i+d+c+d+j+u+d+u
    core = f+u+c+u
    return e+(t+t+core+e)*6, e+(t+core+t+e)*6


def combine_affine(x, y, p):
    out = []
    for state, a, b in x:
        dest, c, d = y[state]
        out.append((dest, a*c % p, (b*c+d) % p))
    return tuple(out)


def controller_test(dag, keys, masks, stats):
    rng = Random(123411)
    for p in (2, 3, 5, 7, 11, 13):
        for _ in range(25):
            ops = [tuple((rng.randrange(3),rng.randrange(1,p),rng.randrange(p))
                         for j in range(3)) for k in range(2)]
            for a,b in dag:
                ops.append(combine_affine(ops[a],ops[b],p))
            a,b = (ops[j] for j in keys)
            assert [x[0] for x in a] == [x[0] for x in b]
            stats['old unequal'] += a != b
            completed = []
            for word in masks:
                node = a
                for c in word[1:]:
                    node = combine_affine(node, b if c == 49 else a, p)
                completed.append(node)
            assert completed[0] == completed[1]
            stats['tests'] += 1


def nested():
    inner = Machine(14)
    d = Outer()
    init, code, end = d.instructions(inner)
    eraser, short = d.eraser()
    words = inner_blocks(inner)
    dag = []

    @lru_cache(None)
    def tree(w):
        if len(w) == 1:
            return w[0]-48
        j = 1 << ((len(w)-1).bit_length()-1)
        dag.append((tree(w[:j]), tree(w[j:])))
        return len(dag)+1

    keys = list(map(tree, words))
    assert len(words[0]) == len(words[1]) and words[0].count(49) == words[1].count(49)
    for i,w in enumerate(words):
        for j in (inner.a, inner.b):
            assert inner.apply(1 << j,w) == 1 << (inner.a+i)

    # Signed mask polynomial 1-X^60 covers all invertible slopes in these fields.
    u, v = b'0'*6, b'1'*6
    m, n = u+v, v+u
    masks = [b'000'+m*60+n, b'000'+n+m*60]
    assert masks[0][-1:] == b'0' and masks[1][-1:] == b'1'
    stats = Counter()
    controller_test(dag, keys, masks, stats)

    # Read each physical binary code from every live site, then use an exact
    # straight-line product for the two expanded words. No 10^13-bit strings.
    z = 1 << 11

    def mapping(w):
        return tuple(d.apply(1 << i,w) for i in range(11,28))

    def apply(x, a):
        assert (x & (z-1)) == 0 and x < 1 << 28
        out = 0
        while x:
            t = x & -x
            out |= a[t.bit_length()-12]
            x ^= t
        return out
    ops = list(map(mapping,code))
    sizes = [(len(w),w.count(49)) for w in code]
    for i,j in dag:
        ops.append(tuple(apply(x,ops[j]) for x in ops[i]))
        sizes.append(tuple(a+b for a,b in zip(sizes[i],sizes[j])))
    assert sizes[keys[0]] == sizes[keys[1]]
    for i,mask in enumerate(masks):
        x = d.apply(z, init)
        for bit in mask:
            x = apply(x,ops[keys[bit-48]])
        assert x == z | (1 << (12+inner.a+i))
        x = d.apply(x, end)
        assert x == (z if i else 3*z)
        assert d.apply(x, eraser) == (0 if i else z)
        if i:
            assert all(d.apply(x,w) == z for w in short)
    length = sum(map(len,(init,end,eraser)))+sizes[keys[0]][0]*len(masks[0])
    ones = sum(w.count(49) for w in (init,end,eraser))+sizes[keys[0]][1]*len(masks[0])
    print('nested',len(dag),len(words[0]),len(masks[0]),'physical lengths',
          list(map(len,(init,*code,end,eraser))), 'length',length,'ones',ones, dict(stats))


def records():
    rng = Random(247703)
    p = 17
    stats = Counter()
    for phases in range(2, 6):
        for trial in range(12):
            # In odd trials all physical p-sets overlap at exactly one
            # point, the common zero. Otherwise all phases are disjoint.
            share = trial % 2
            def site(j, x):
                return (0 if x == 0 else j*(p-1)+x) if share else j*p+x

            tags = [0]*phases if share else [rng.randrange(2) for _ in range(phases)]
            size = phases*(p-share)+share
            horizon = 2*phases  # direct small bound, check the union estimate
            assert p*horizon-horizon*(horizon-1)//2 > size
            slots = [list(range(size)) for _ in range(2)]
            out = [None]*size
            for j in range(phases):
                for b in range(3):
                    a, c = rng.randrange(1,p), (0 if share else rng.randrange(p))
                    h = rng.randrange(phases)
                    for x in range(p):
                        v = (a*x+c)%p
                        if b < 2:
                            slots[b][site(j,x)] = site(h,v)
                        else:
                            out[site(j,x)] = (tags[j],v)
            paths = [tuple(rng.randrange(2) for _ in range(16)) for _ in range(2)]
            S = sorted({w[:i] for w in paths for i in range(len(w)+1)})

            @lru_cache(None)
            def follow(w):
                if not w:
                    return tuple(site(0,x) for x in range(p))
                return tuple(slots[w[-1]][y] for y in follow(w[:-1]))
            def labels(pos):
                return (out[pos[0]][0], tuple(out[x][1] for x in pos))

            rows, rep = {}, {}
            for w in S:
                pos = follow(w)
                tag, y = labels(pos)
                assert len(set(y)) == p
                assert all(out[s][0] == tag for s in pos)
                rows[w] = (tag, tuple(pos[y.index(i)] for i in range(p)))
                rep[w] = frozenset(pos)
                stats['prefixes'] += 1
            prev = {w:(rows[w][0],) for w in S}
            chosen = None
            for j in range(horizon):
                # Apply all tests of length j+1 to the states in label order.
                @lru_cache(None)
                def tails(pos, depth):
                    if depth == 0:
                        tag, y = labels(pos)
                        a = (y[1]-y[0]) % p
                        assert a and all(x == (a*i+y[0])%p for i,x in enumerate(y))
                        return (tag,a,y[0])
                    return tuple(tails(tuple(row[i] for i in pos),depth-1) for row in slots)
                nxt = {w:(prev[w],tails(rows[w][1],j+1)) for w in S}
                assert len(set(nxt.values())) <= horizon
                for u,v in combinations(S,2):
                    if nxt[u] != nxt[v]:
                        meet = len(rep[u] & rep[v])
                        assert meet <= 1
                        stats['intersect once'] += meet
                if len(set(nxt.values())) == len(set(prev.values())):
                    chosen = prev
                    break
                prev = nxt
            assert chosen is not None
            stats['max depth'] = max(stats['max depth'], j)
            code = {}
            for w in S:
                for c in range(2):
                    v = w+(c,)
                    if v not in chosen:
                        continue
                    u = chosen[w]
                    item = (chosen[v], tails(tuple(slots[c][i] for i in rows[w][1]),0))
                    if (u,c) in code:
                        assert code[u,c] == item
                        stats['duplicates'] += 1
                    code[u,c] = item
            for word in paths:
                u, (tag, y) = chosen[()], labels(follow(()))
                for i,c in enumerate(word,1):
                    u,(tag,a,b) = code[u,c]
                    y = tuple((a*x+b) % p for x in y)
                    assert (tag, y) == labels(follow(word[:i]))
                    stats['labels'] += len(y)
    print('records', dict(stats))


if __name__ == '__main__':
    records()
    nested()
