"""Binary compiler and finite checks for the shared-table construction.

Use python -B checks/two_returns.py. Standard Python, no downloads.
The two large erasers are checked by forward and backward endpoint masks.
The small eraser uses four designated cuts and a complete three-state test.
"""
from collections import Counter, deque
from hashlib import sha256
from itertools import product
from math import comb

from column import Table


def mask(sites):
    return sum(1 << i for i in sites)


class Machine(Table):
    def __init__(self, k):
        super().__init__(k + 2)
        self.k = self.a = k
        self.b = k + 1
        self.work = (1 << k) - 1
        self.L = self.q - 6
        self.triples = [self.generate(back) for back in (False, True)]

    def generate(self, back):
        """Right rotations of any consecutive triple outside the guard."""
        L = self.L
        shift = b'111' + self.turn(-2, back)
        op = b'11' if back else b'1111'
        period = L if L % 2 else L // 2
        words = {(2 + 2*t) % L: shift*t + op + shift*((-t) % period)
                 for t in range(period)}
        if not L % 2:
            # Synthesize a right rotation on 1,2,3 via 0,1,2 and 2,3,4.
            queue = deque([((0, 1, 2, 3, 4), ())])
            known = set()
            while queue:
                seq, moves = queue.popleft()
                if seq == (0, 3, 1, 2, 4):
                    break
                if seq in known:
                    continue
                known.add(seq)
                for j in (0, 2):
                    res = seq[:j] + seq[j+2:j+3] + seq[j:j+2] + seq[j+3:]
                    queue.append((res, moves+(j,)))
            assert seq == (0, 3, 1, 2, 4)
            for i in range(1, L, 2):
                words[i] = b''.join(words[(i-1+j) % L] for j in moves)
        for i in range(L):
            for j in range(L):
                new = (i + ((j-i) % L+1) % 3) % L if (j-i) % L < 3 else j
                assert self.apply(1 << (j+6), words[i], back) == 1 << (new+6)
            for guard in (0, 42 if back else 21):
                assert self.apply(guard, words[i], back) == guard
        return words

    def assign(self, required, x, y, back=False):
        """Map labeled sites as required, using guards starting at x and y."""
        left = [(i+x+6) % self.q for i in range(self.L)]
        right = [(i+y+6) % self.q for i in range(self.L)]
        assert set(required) <= set(left) and set(required.values()) <= set(right)
        assert len(set(required.values())) == len(required)
        free = [i for i in left if i not in required]
        spare = [i for i in right if i not in required.values()]
        full = {**required, **dict(zip(free, spare))}
        want = [right.index(full[i]) for i in left]
        # want gives destinations in original order. Sort by triple moves.
        if sum(v > w for j, v in enumerate(want) for w in want[j+1:]) % 2:
            i, j = map(left.index, free[:2])
            want[i], want[j] = want[j], want[i]
        parts = [self.turn(-x, back)]

        def move(j):
            parts.append(self.triples[back][j])
            want[j:j+3] = want[j+2:j+3] + want[j:j+2]

        for j in range(self.L-2):
            h = want.index(j)
            while h > j+1:
                move(h-2)
                h -= 2
            if h == j+1:
                move(j)
                move(j)
        assert want == list(range(self.L))
        parts.append(self.turn(y, back))
        return b''.join(parts)

    def sparse(self, pairs, back=False):
        starts, ends = set(pairs), set(pairs.values())

        def gap(used):
            return next(i for i in range(self.k-5) if used.isdisjoint(range(i, i+6)))
        w = self.assign(pairs, gap(starts), gap(ends), back)
        for i, j in pairs.items():
            assert self.apply(1 << i, w, back) == 1 << j
        return w

    def relocate(self, x, y, back=False):
        if x == y:
            return b''
        guard = 42 if back else 21

        def outside(bits):
            g = next(i for i in range(self.k-5) if (bits >> i) & 63 == guard)
            return g, [i for i in range(self.k) if bits >> i & 1 and not g <= i < g+6]
        i, left = outside(x)
        j, right = outside(y)
        assert len(left) == len(right)
        pairs = {self.a: self.a, self.b: self.b, **dict(zip(left, right))}
        return self.assign(pairs, i, j, back)

    def grow(self, index, target, back=False):
        first = 1 if back else 6
        word = self.sparse({self.a: self.a, self.b: self.b, index: first}, back)
        word += b''.join(self.local(i, back) for i in ((0, 2, 4) if back else (4, 2, 0)))
        v = (42 | 128) if back else (21 | 64)
        while v.bit_count() < target.bit_count():
            u = (42 | 128) if back else (21 | 256)
            u |= ((1 << (v.bit_count()-4))-1) << 10
            word += self.relocate(v, u, back) + self.local(6, back)
            v = u | (512 if back else 64)
        word += self.relocate(v, target, back)
        assert self.apply(1 << index, word, back) == target
        return word

    def eraser(self, small=False):
        k = self.k
        filt = b''.join(self.local(i) for t in (0, 1)
                        for i in reversed(range(t, k-3, 2))) + self.local(2)
        assert self.apply(self.work, filt) == 1
        y = next(i for i in range(k) if self.apply(1 << i, filt))
        v = self.work ^ mask(range(3, 14, 2))
        tail = self.grow(y, v, True)[::-1] + filt
        bits = 21 | (((1 << (k-9))-1) << 6)
        word = bytearray(self.grow(0, bits))
        cuts = {}
        for w in range(k-6, 5, -1):
            level = [x for x in range(1 << k) if x.bit_count() == w and
                     any((x >> i) & 63 == 21 for i in range(k-5))]
            if small:
                level = [level[-1]] if w != 6 else [level[0], level[len(level)//2]]
            for x in level:
                word += self.relocate(bits, x)
                bits = x
                cuts[len(word)] = bits
            if w > 6:
                mid = 21 | 64 | (((1 << (w-4))-1) << 10)
                word += self.relocate(bits, mid) + self.local(6)
                bits = mid ^ 64
        word += self.relocate(bits, mask(range(0, 12, 2)))
        word += b''.join(self.local(i) for i in reversed(range(0, 12, 2)))
        word += tail
        return bytes(word), cuts

    def instructions(self):
        a, b = self.a, self.b
        t = self.sparse({0: 0, a: b, b: a})
        u = self.sparse({0: b, a: a, b: 0})
        i = (self.sparse({0: 7, b: 9, a: a}) + self.local(7)
             + self.sparse({7: 0, 9: b, a: a}))
        j = (self.sparse({0: 10, a: 8, b: b}) + self.local(7)
             + self.sparse({8: a, b: b}))
        x, y = 1 << a, 1 << b
        for word, targets in zip((t, u, i, j), ((1, y, x), (y, x, 1), (0, x, 1 | y), (x, x, y))):
            assert tuple(self.apply(r, word) for r in (1, x, y)) == targets
        return t, u, i, j


def all_deletions(k):
    m = Machine(k)
    m.instructions()
    c, cuts = m.eraser()
    a, b = 1 << m.a, 1 << m.b
    x, y, z = 1, a, b
    for pos, digit in enumerate(c, 1):
        x, y, z = (m.step(r, digit) for r in (x, y, z))
        if pos in cuts:
            assert (x, y, z) == (cuts[pos], a, b)
    assert (x, y, z) == (0, a, b)

    # Inverse image of s, other work, a and b at each cut. Together
    # with prefix masks the intersections are the actual endpoint test.
    x, w, y, z = 1, m.work ^ 1, a, b
    later = []
    for pos in reversed(range(len(c))):
        x, w, y, z = (m.step(r, c[pos], True) for r in (x, w, y, z))
        if pos in cuts:
            assert (x, w, y, z) == (m.work ^ cuts[pos], 0, a, b)
            assert all(cuts[pos] & t for t in later)
            later.append(x)
    assert len(later) == len(set(later)) == len(cuts)
    print(k, 'working,', len(later), 'cuts,', comb(len(later), 2), 'pairs,',
          len(c), 'bits,', sha256(c).hexdigest())


def both_returns():
    m = Machine(14)
    c, cuts = m.eraser(small=True)
    t, u, i, j = m.instructions()
    a, b = 1 << m.a, 1 << m.b
    n = 3
    assert len(cuts) == n+1
    deletions = [c[:r]+c[s:] for r in cuts for s in cuts if r < s]
    for h in deletions:
        assert all(m.apply(x, h) == x for x in (a, b, 1))
    # These are trial common returns on the binary-induced tables only.
    # Their validity is checked directly on all such tables below.
    W = deletions[0]
    f = i+W+j
    alternatives = [i+W+(c+W)*r+j for r in range(1, n*n+1)]
    assert m.apply(a, f) == a and m.apply(b, f) == a | b
    for h in alternatives:
        assert m.apply(a, h) == a and m.apply(b, h) == b

    def assemble(f0, c0):
        core = f0+u+c0+u
        return (t+t+core, t+core+t)

    blocks = assemble(f, c)
    silent = [w for g in alternatives for d in deletions for w in assemble(g, d)]
    assert all(m.apply(x, h) == x for h in silent for x in (a, b))
    e = silent[0]
    for block, y in zip(blocks, (a, b)):
        assert all(m.apply(x, block) == y for x in (a, b))
    words = [e+(w+e)*6 for w in blocks]
    assert len(words[0]) == len(words[1]) and sum(words[0]) == sum(words[1])
    for h in range(m.q):
        assert [m.apply(a, w+b'0'*h) for w in words] == [1 << ((v+h) % m.q) for v in (m.a, m.b)]

    stats = Counter()
    # Read each primitive binary instruction, then multiply the induced
    # maps in the same order as in the actual strings checked above.
    for table in product(range(n), repeat=2*n):
        points = tuple(range(n))

        def read(w):
            out = []
            for v in points:
                for digit in w:
                    v = table[(digit-48)*n+v]
                out.append(v)
            return tuple(out)

        def mul(*maps):
            r = points
            for d in maps:
                r = tuple(d[x] for x in r)
            return r

        def perm(d, domain):
            return {d[x] for x in domain} == domain

        T, U, I, J, C = map(read, (t, u, i, j, c))
        A = list(map(read, deletions))
        Q = A[0]
        Z = set(Q)
        assert all(perm(mul(h, Q), Z) for h in A)
        R = mul(C, Q)
        assert perm(R, Z)
        F = mul(I, Q, J)
        H = [mul(I, Q, *((R,)*r), J) for r in range(1, n*n+1)]
        for x in points:
            for y in points:
                r = next(r for r, h in enumerate(H, 1) if (h[x], h[y]) == (F[x], F[y]))
                stats['first j', r] += 1

        def main(g, d):
            v = mul(g, U, d, U)
            return (mul(T, T, v), mul(T, v, T))

        all_silent = [h for g in H for d in A for h in main(g, d)]
        E = all_silent[0]
        Y = set(E)
        assert all(perm(mul(h, E), Y) for h in all_silent)
        assert all(perm(mul(h, E), Y) for d in A for h in main(F, d))
        actions = [mul(h, E) for h in main(F, C)]
        assert all(perm(h, Y) for h in actions)
        assert all(mul(E, *((h,)*6)) == E for h in actions)
        stats['rank', len(Z), len(Y)] += 1
        if any(R[x] != x for x in Z):
            stats['moved inner', len(Z)] += 1
        if any(h[x] != x for h in actions for x in Y):
            stats['moved outer', len(Y)] += 1
        if table[:2] == (1, 0) and table[3:] == (2, 0, 1):
            assert all(read(w) == E for w in words)

    print('Toy lengths', len(c), len(W), len(e), len(words[0]), 'ones', words[0].count(49))
    print('sha256', *(sha256(w).hexdigest() for w in words))
    print('Three-state checks', sorted(stats.items()))


if __name__ == '__main__':
    both_returns()
    for k in (14, 15):
        all_deletions(k)
