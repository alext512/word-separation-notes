"""Cut construction and both acceptance tests. Python 3.11+, no downloads.

Compile the elementary binary instructions and the lemma's literal list
recursion. Store long words as a straight-line program with exact counts.
Test all binary three-state tables with endpoint uniqueness in each component.
"""
from collections import Counter
from functools import cache
from itertools import combinations, groupby, product
from math import factorial

from column import Table
from relations import bits, closure, ident, image, mul, table, transpose, ufa
from protected import Machine

N = 3
R = list(product(range(1 << N), repeat=N))


def encode(a):
    return sum(s << (N*i) for i, s in enumerate(a))


I = encode(ident(N))
decode = [table(N, z) for z in range(len(R))]


def multiplication_table():
    out = [[0]*len(R) for _ in R]
    for j, b in enumerate(decode):
        d = [image(s, b) for s in range(1 << N)]
        for i, (x, y, z) in enumerate(decode):
            out[i][j] = d[x] | (d[y] << N) | (d[z] << (N+N))
    return out


class Program:
    def __init__(self):
        # Entries 0,1 are literal symbols. Entry 2 denotes the empty word.
        self.size = [(1, 0), (0, 1), (0, 0)]
        self.rules = []
        self.memo = {}

    def add(self, x, y):
        if x == 2 or y == 2:
            return y if x == 2 else x
        if (x, y) not in self.memo:
            self.memo[x, y] = len(self.size)
            self.size.append(tuple(a+b for a, b in zip(self.size[x], self.size[y])))
            self.rules.append((x, y))
        return self.memo[x, y]

    def word(self, *args):
        layer = list(args)
        if not layer:
            return 2
        while len(layer) > 1:
            layer = [self.add(x, y) for x, y in zip(layer[::2], layer[1::2])] + (
                layer[-1:] if len(layer) % 2 else [])
        return layer[0]

    def repeat(self, z, k):
        a = 2
        while k:
            if k % 2:
                a = self.add(a, z)
            k //= 2
            if k:
                z = self.add(z, z)
        return a

    def binary(self, text):
        assert set(text) <= {48, 49}
        w = self.word(*(self.repeat(i-48, len(list(t))) for i, t in groupby(text)))
        assert self.size[w] == (text.count(48), text.count(49))
        return w

    def read_small(self, h):
        states = range(h.q)
        d = [tuple(h.step(1 << x, d) for x in states) for d in (48, 49)]
        d.append(ident(h.q))
        for x, y in self.rules:
            d.append(mul(d[x], d[y]))
        return d

    def test(self, h, word, z, n=N):
        d = self.read_small(h)
        for t in (self.B, self.G, *self.menu, self.X, self.Y):
            expected = 0 if t == self.B or t == self.Y else 1 << z
            assert d[t][z] == expected
            if isinstance(h, Machine):
                for i in (h.a, h.b):
                    assert d[t][i] == 1 << i
        x, y = word
        assert self.size[x] == self.size[y]
        if isinstance(h, Machine):
            a, b = h.a, h.b
            assert (d[self.u][a], d[self.u][b]) == (1 << b, 1 << a)
            assert (d[self.v][a], d[self.v][b]) == (1 << a, 0)
            start = b if n % 2 else a
            assert {d[x][start], d[y][start]} == {1 << a, 1 << b}
        else:
            start = z
            assert d[x][start] == 1 << z and not d[y][start]
        for j in range(h.q):
            left = h.apply(d[x][start], b'0'*j)
            right = h.apply(d[y][start], b'0'*j)
            assert left.bit_count() == 1 and not (left & right)
            assert right.bit_count() == isinstance(h, Machine)
        print(h.q, 'states, length', sum(self.size[x]), 'ones', self.size[x][1],
              'instructions', len(self.rules), 'endpoints', d[x][start], d[y][start])

    def build(self, h, n=N):
        z = 11
        if isinstance(h, Machine):
            text, cuts = h.eraser(small=True)
            a, b = h.a, h.b
            head = h.sparse({0: z, z: 0, a: a, b: b})
            cuts = [i+len(head) for i in cuts]
            text = head+text+head
        else:
            text, cuts = h.build()
            cuts = list(cuts)
        l, r = next((i, j) for i, j in combinations(cuts, 2)
                    if text[i:j].count(48) % h.q == 0)
        cuts = sorted([l, r] + [i for i in cuts if i not in (l, r)][:n])
        assert len(cuts) == n+2
        offsets = [0]+cuts+[len(text)]
        parts = [self.binary(text[i:j]) for i, j in zip(offsets, offsets[1:])]
        prefixes = [self.word(*parts[:i]) for i in range(1, len(parts))]
        suffixes = [self.word(*parts[i:]) for i in range(1, len(parts))]
        self.B = self.word(*parts)
        extra = bytes(sorted(text[l:r]))
        self.G = self.word(self.binary(extra), prefixes[cuts.index(l)], suffixes[cuts.index(r)])
        assert self.size[self.B] == self.size[self.G]
        self.menu = [self.G]+[self.word(prefixes[i], suffixes[j])
                              for i, j in combinations(range(n+2), 2)]
        self.trace = [2]
        for _ in range(n):
            prev = self.trace[-1]
            self.trace.append(self.word(prev, *(self.add(t, prev) for t in self.menu+[2])))
        e = self.trace[-1]
        assert self.size[e] == tuple(t*sum((len(self.menu)+2)**i for i in range(n))
                                     for t in map(sum, zip(*(self.size[i] for i in self.menu))))
        self.X, self.Y = (self.word(e, self.repeat(self.word(t, e), factorial(n)))
                          for t in (self.G, self.B))
        assert self.size[self.X] == self.size[self.Y]
        self.direct = tuple(self.word(self.repeat(self.X, n), t, self.repeat(self.X, 2*n*n))
                            for t in (self.X, self.Y))
        if not isinstance(h, Machine):
            self.test(h, self.direct, z)
            return
        split = self.binary(h.sparse({a: 9, b: b})+h.local(7)+h.sparse({7: z, 9: a, b: b}))
        fold = self.binary(h.sparse({z: 10, b: 8, a: a})+h.local(7)+h.sparse({8: a, a: b}))
        j = self.binary(h.sparse({a: z, z: a, b: b}))
        k = self.binary(h.sparse({b: z, z: b, a: a}))
        x, y = self.X, self.Y
        self.u = self.word(split, y, j, x, j, k, x, k, fold)
        self.v = self.word(split, x, j, y, j, k, y, k, fold)
        assert self.size[self.u] == self.size[self.v]
        c = self.repeat(self.u, 2*n+1)
        f = self.word(self.repeat(self.u, n), self.v, self.repeat(self.u, n))
        self.sym = tuple(self.word(self.repeat(f, n*n), t, self.repeat(c, n*n))
                         for t in (c, f))
        self.test(h, self.sym, z, n)


def components(a, b):
    # Restrict to equivalence classes of mutual reachability.
    c = closure(tuple(x | y | t for x, y, t in zip(a, b, ident(N))))
    result = []
    x = (1 << N)-1
    while x:
        i = next(bits(x))
        s = c[i] & transpose(c)[i]
        x &= ~s
        result.append(s)
    return result


@cache
def restrict(x, i):
    return tuple(s & i if i >> j & 1 else 0 for j, s in enumerate(x))


def tables():
    for a, b in product(R, repeat=2):
        groups = components(a, b)
        if all(ufa(restrict(a, i), restrict(b, i)) for i in groups):
            yield encode(a), encode(b), groups, ufa(a, b)


@cache
def partition(x):
    # Minimum DISJOINT rectangle factorization by first remaining one.
    if not any(x):
        return ()
    i = next(j for j, s in enumerate(x) if s)
    j = x[i] & -x[i]
    best = None
    for a in range(1, 1 << N):
        if not (a >> i & 1):
            continue
        inter = (1 << N)-1
        for t in bits(a):
            inter &= x[t]
        b = inter
        while b:
            if b & j:
                y = tuple(z ^ b if a >> r & 1 else z for r, z in enumerate(x))
                candidate = ((a, b),)+partition(y)
                if best is None or len(candidate) < len(best):
                    best = candidate
            b = (b-1) & inter
    assert best is not None
    return best


def ordinary(a, b):
    c = mul(a, b)
    for x, y in zip(a, c):
        assert y.bit_count() == sum(b[i].bit_count() for i in bits(x))
    return c


def check_jump(trace, menu, missed, stat):
    if not any(trace[-1]):
        stat['zero'] += 1
        return
    sizes = [len(partition(x)) for x in trace]
    assert all(v >= w for v, w in zip(sizes, sizes[1:]))
    i = next(j for j in range(N) if sizes[j] == sizes[j+1])
    s = sizes[i]
    rect = partition(trace[i])
    u = tuple(sum(1 << j for j, (a, b) in enumerate(rect) if a >> r & 1) for r in range(N))
    v = tuple(b for a, b in rect)
    assert ordinary(u, v) == trace[i]
    stat['rank', s] += 1
    stat['step', i] += 1

    def inside(t):
        return ordinary(ordinary(v, t), u)

    perms = [inside(h) for h in menu+[ident(N)]]
    assert all(set(w) == set(ident(s)) for w in perms)
    g = ident(s)
    for k in range(i, N):
        y = g
        for h in perms:
            y = ordinary(ordinary(y, h), g)
        g = y
        assert ordinary(ordinary(u, g), v) == trace[k+1]
    central = ordinary(inside(missed), g)
    assert set(central) == set(ident(s))
    stat['moving'] += central != ident(s)


def exhaustive(pr, collection, times):
    stat = Counter()
    for a, b, groups, unique in collection:
        d = [a, b, I]
        for x, y in pr.rules:
            d.append(times[d[x]][d[y]])
        x, y = (d[z] for z in pr.direct)
        assert not x & ~y
        stat['strict inclusion'] += x != y
        if hasattr(pr, 'sym'):
            x, y = (d[z] for z in pr.sym)
            assert x == y
            stat['swap vs projection differ before lift'] += d[pr.u] != d[pr.v]
        if unique:
            assert d[pr.X] == d[pr.Y] == d[pr.trace[-1]]
            check_jump([decode[d[z]] for z in pr.trace], [decode[d[z]] for z in pr.menu],
                       decode[d[pr.B]], stat)
        else:
            for i in groups:
                assert (restrict(decode[d[pr.X]], i) == restrict(decode[d[pr.Y]], i)
                        == restrict(decode[d[pr.trace[-1]]], i))
            stat['global X,Y differ beyond components'] += d[pr.X] != d[pr.Y]
    print('Checks', sorted(stat.items(), key=str))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    times = multiplication_table()
    allowed = list(tables())
    print('eligible by components', len(allowed), 'endpoint', sum(a[-1] for a in allowed))
    for machine in (Table(14), Machine(15)):
        program = Program()
        program.build(machine)
        exhaustive(program, allowed, times)
    # Exercise even n in the compiled device as well.
    Program().build(Machine(17), n=4)
