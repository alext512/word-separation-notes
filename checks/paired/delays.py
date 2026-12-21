"""Binary compiler and finite stress tests for the waiting examples and comparison lemmas."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product, combinations
from math import gcd, lcm
from random import Random

from column import Table
from two_returns import Machine
from twins import build, opposite, wait


class Delay(Table):
    def __init__(self, q, r):
        super().__init__(q)
        self.r = r
        self.orbit = list(range(11, 11+r))
        assert self.orbit[-1] < q
        self.L = q-6
        self.triples = [Machine.generate(self, False)]

    def cycle(self):
        orb = self.orbit
        w = Machine.assign(self, dict(zip(orb, orb[1:]+orb[:1])), 0, 0)
        return wait(w + b'1' * (-w.count(49) % 6), self.q)

    def grow(self, index, target, back=False):
        if back:
            return super().grow(index, target, True)
        assert index == 11 and target & 63 == 21
        # The nonzero waits are first merged. Keep site 11 outside.
        active = self.orbit[1:]
        w = b''
        while len(active) > 1:
            dest = [7, 9] + list(range(12, 12+len(active)-2))
            w += Machine.assign(self, {11: 11, **dict(zip(active, dest))}, 0, 0)
            w += self.local(6)
            active = [7]+dest[2:]
        w += Machine.assign(self, {11: 6, active[0]: 11}, 0, 0)
        for t in (4, 2, 0):
            w += self.local(t)
        x = 21 | 64

        def move(y, reserve=11):
            a = [i for i in range(6, self.q) if x >> i & 1]
            b = [i for i in range(6, self.q) if y >> i & 1]
            assert len(a) == len(b)
            return Machine.assign(self, {11: reserve, **dict(zip(a, b))}, 0, 0)

        while x.bit_count() < target.bit_count():
            full = [8]+[i for i in range(10, self.q) if i != 11][:x.bit_count()-4]
            y = 21 | sum(1 << i for i in full)
            w += move(y)+self.local(6)
            x = y | 64
        w += move(target, self.q-1)
        assert self.apply(1 << 11, w) == target
        assert target >> (self.q-1) == 0
        for p in self.orbit[1:]:
            assert self.apply(1 << p, w) == 1 << (self.q-1)
        return w


def compile_delay(q, r):
    d = Delay(q, r)
    p = d.cycle()
    segs, vecs = build(d, 3)
    b = b''.join(segs)
    z = 1 << 11
    assert d.apply(z, opposite(p)) == z
    assert all(d.apply(z, opposite(w)) == z for w in segs)
    x = z
    for i in range(2*r+1):
        assert x == 1 << (11+i%r)
        assert d.apply(x, b) == (0 if i%r == 0 else z)
        x = d.apply(x, p)
    x = z
    for w, v in zip(segs, vecs):
        x = d.apply(x, w)
        assert x == v
    yes, no = z, d.all ^ z
    for j in reversed(range(1, len(segs))):
        yes = d.apply(yes, reversed(segs[j]), True)
        no = d.apply(no, reversed(segs[j]), True)
        assert not no and yes == d.all ^ vecs[j-1]
        assert all(t & yes for t in vecs[:j-1])
    print('wait', q, r, len(p), 'eraser', len(b), len(vecs), sha256(b).hexdigest())
    # Four designated cuts, enough for a degree-three deterministic test.
    cuts = [1, 3, 5, len(vecs)]
    alts = [b''.join(segs[:i]+segs[j:]) for i, j in combinations(cuts, 2)]
    for w in alts:
        assert d.apply(z, w) == d.apply(z, opposite(w)) == z
    return d, p, b, alts


def comp(a, b):
    return tuple(b[i] for i in a)


def power(a, k):
    acc = tuple(range(len(a)))
    while k:
        if k & 1:
            acc = comp(acc, a)
        a = comp(a, a)
        k >>= 1
    return acc


def generated(gens, degree):
    identity = tuple(range(degree))
    found = {identity: ()}
    queue = [identity]
    for a in queue:
        for i, g in enumerate(gens):
            c = comp(a, g)
            if c not in found:
                found[c] = found[a]+(i,)
                queue.append(c)
    return found


def deterministic(d, p, b, alts):
    # Evaluate actual blocks of bits on every labeled three-state table.
    q, r = d.q, d.r
    maps = list(product(range(3), repeat=3))
    mult = [[maps.index(comp(x, y)) for y in maps] for x in maps]
    index, dag = {}, []

    def node(w):
        if len(w) == 1:
            return w[0]-48
        if w in index:
            return index[w]
        j = 1 << ((len(w)-1).bit_length()-1)
        a, c = node(w[:j]), node(w[j:])
        index[w] = len(dag)+2
        dag.append((a, c))
        return index[w]

    keys = list(map(node, [p, b]+alts))
    acts = []
    ret = []
    for i, j in product(range(27), repeat=2):
        vs = [i, j]
        for x, y in dag:
            vs.append(mult[vs[x]][vs[y]])
        wait_map, block, *cuts = [maps[vs[k]] for k in keys]
        gens = cuts+[comp(power(wait_map, a), block) for a in (1, 2)]
        reps = generated(gens, 3)
        best = min(reps, key=lambda a: len(set(a)))
        old = tuple(range(3))
        for t in ret:
            old = comp(old, gens[t])
        if len(set(old)) > len(set(best)):
            ret.extend(reps[best])
        acts.append((wait_map, block, gens))
    stats = Counter()
    for wait_map, b_map, gens in acts:
        e = tuple(range(3))
        for t in ret:
            e = comp(e, gens[t])
        y = sorted(set(e))
        stats[len(y)] += 1

        def shrink(g):
            c = comp(g, e)
            assert {c[t] for t in y} == set(y)
            return tuple(y.index(c[t]) for t in y)

        k = generated([shrink(g) for g in gens], len(y))
        for t in range(4*r):
            v = shrink(comp(power(wait_map, t), b_map))
            stats['outside K'] += v not in k
        # Omit the large exponent as an ablation and compare the two words.
        delta = 2 if r == 3 else 6
        i = r
        v0, v1, v2 = [shrink(comp(power(wait_map, i+j*delta), b_map))
                      for j in range(3)]
        stats['unpowered unequal'] += comp(v0, v2) != comp(v1, v1)
        assert comp(power(v0, 36), power(v2, 36)) == power(v1, 72)
    assert sum(stats[i] for i in (1, 2, 3)) == 729
    ret_word = b''.join((alts+[p+b, p+p+b])[i] for i in ret)
    assert d.apply(1 << 11, ret_word) == d.apply(1 << 11, opposite(ret_word)) == 1 << 11
    print('binary', q, 'nodes', len(dag), 'return', ret, 'stats', dict(stats))


def affine_waits():
    """Several parent nodes, an actual P table and an affine output lookup."""
    rng = Random(471216)
    stats = Counter()
    r = 79
    for p, b, t in product((29, 37, 59, 101, 103), (1, 2, 3), (1, 2, 3)):
        d, n = p*b, p*b*t
        assert p > 8*n/r and (p-1) % r
        for trial in range(13):
            def affine():
                tags = rng.sample(range(b), b)
                out = []
                for i in tags:
                    a = rng.randrange(1, p) if trial % 3 else 1
                    u = rng.randrange(p)
                    out.extend(i*p+(a*x+u) % p for x in range(p))
                assert sorted(out) == list(range(d))
                return out
            step = tuple((j+1) % t * d + x for j in range(t) for x in affine())
            finish = tuple(x for j in range(t) for x in affine())
            def act(h):
                return comp(power(step, h)[:d], finish)
            # Tail classes via the shift relation. A shift of t has
            # affine relabeling on the whole level, with possible parent
            # permutation. A shift of t*lcm(1,...,b) fixes each parent.
            shift = t*lcm(*range(1,b+1))
            delta = shift*(p-1)
            assert gcd(delta,r) == 1
            base = r*((n+r-1)//r)
            a, c, e = (act(base+i*delta) for i in range(3))
            for z, y, x in zip(a, c, e):
                assert z//p == y//p == x//p and (z-2*y+x)%p == 0
            stats['raw fails'] += comp(c, c) != comp(a, e)
            exponent = (p-1)*lcm(*range(1,b+1))
            assert comp(power(a, exponent), power(e, exponent)) == power(c, 2*exponent)
            stats['trials'] += 1
            stats['nonconstant'] += a != c
            stats['points'] += n
    print('affine wait tables', dict(stats))


def subgroups(degree):
    """Enumerate all subgroups, and test descent without assuming normality."""
    sym = list(permutations(range(degree)))
    idx = {p: i for i, p in enumerate(sym)}
    length = len(sym)
    mult = [[idx[comp(a,b)] for b in sym] for a in sym]
    inv = [row.index(0) for row in mult]

    def enlarged(group, add):
        found = set(group)
        todo = list(group)
        for t in todo:
            u = mult[t][add]
            if u not in found:
                for s in group:
                    w = mult[u][s]
                    if w not in found:
                        found.add(w)
                        todo.append(w)
        return frozenset(found)

    start = frozenset([0])
    groups, known = [start], {start: ()}
    for g in groups:
        left = set(range(length))-g
        while left:
            a = next(iter(left))
            left.difference_update(mult[a][x] for x in g)
            h = enlarged(g,a)
            if h not in known:
                groups.append(h)
                known[h] = known[g]+(a,)
    assert len(groups) == {3: 6, 4: 30, 5: 156}[degree]
    groups.sort(key=len)
    normalizer = {h: {i for i in range(length)
                      if all(mult[mult[i][j]][inv[i]] in h for j in known[h])}
                  for h in groups}
    def primitive(g):
        if len({sym[i][0] for i in g}) != degree:
            return False
        for k in range(2,degree):
            if degree % k == 0:
                for others in combinations(range(1,degree), k-1):
                    block = {0, *others}
                    if all(len({sym[i][j] for j in block} & block) in (0,k) for i in g):
                        return False
        return True

    prim = {g for g in groups if primitive(g)}
    def radical(g):
        # Intersection of the kernels of all simple images.
        maximal = []
        for h in reversed(groups):
            if h < g and g <= normalizer[h] and not any(h <= a for a in maximal):
                maximal.append(h)
        return g.intersection(*maximal)
    kernels = {g: radical(g) for g in groups}
    stats = Counter()
    for k in prim:
        valid = [g for g in groups if k <= normalizer[g]]
        heights = {}
        for h in valid:
            l = frozenset(mult[a][b] for a in k for b in h)
            assert l in prim and l <= normalizer[h]
            if len(h) == 1:
                heights[h] = 0
                continue
            assert kernels[h] < h
            levels = []
            for u in valid:
                if u <= kernels[h]:
                    assert u < h
                    stats['steps'] += 1
                    stats['not normal in previous'] += not h <= normalizer[u]
                    levels.append(heights[u])
            heights[h] = 1+max(levels)
            stats['height'] = max(stats['height'], heights[h])
    print('group lattice', degree, len(groups), len(prim), dict(stats))
    if degree == 5:
        assert stats['not normal in previous']


if __name__ == '__main__':
    deterministic(*compile_delay(17, 3))
    deterministic(*compile_delay(18, 5))
    affine_waits()
    for degree in (3, 4, 5):
        subgroups(degree)
