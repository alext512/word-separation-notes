"""Finite checks for Boolean identities and common returns. Python 3.11+."""
from collections import deque
from itertools import combinations, product
from math import lcm

if not __debug__:
    raise SystemExit("Run without -O so the assertions are enabled.")


def fibonacci():
    f = ["0", "01"]
    while len(f) <= 26:
        f.append(f[-1] + f[-2])
    for i in range(2, 25):
        w, nxt = f[i][:-2], f[i+2][:-2]
        long_gap = f[i][-2:] + f[i-1]
        assert nxt == w + long_gap + w
        assert all(w + g + w in nxt for g in ("01", "10"))
        assert f[i+1] == w + long_gap
    return f


def images(rows):
    """Subset images in increasing order of the input bit mask."""
    masks = [0]
    for row in rows:
        masks += [x | row for x in masks]
    return tuple(masks)


def rank(rows, n):
    """A rank-d factorization expresses each row as a union of d generators."""
    for d in range(n+1):
        for generators in combinations(range(1, 1 << n), d):
            if set(rows).issubset(images(generators)):
                return d
    raise AssertionError("Singleton generators suffice")


class Tables:
    def __init__(self, n):
        self.n = n
        self.exponent = lcm(*range(1, n+1))
        rows = list(product(range(1 << n), repeat=n))
        self.functions = [images(x) for x in rows]
        index = {x:i for i, x in enumerate(self.functions)}
        self.unit = index[tuple(range(1 << n))]
        self.m = [[index[tuple(g[j] for j in f)] for g in self.functions]
                  for f in self.functions]
        self.families = [frozenset(f) for f in self.functions]
        self.perms = [i for i, F in enumerate(self.families) if len(F) == 1 << n]
        self.inside = {}
        for i, rel in enumerate(rows):
            for p in self.perms:
                if all(x & y for x, y in zip(rel, rows[p])):
                    self.inside[i] = p
                    break
        self.ranks = [rank(x, n) for x in rows]
        assert all(i in self.inside for i, r in enumerate(self.ranks) if r == n)

    def evaluate(self, word, letters, start=None):
        value = self.unit if start is None else start
        for a in word:
            value = self.m[value][letters[a]]
        return value

    def coverage(self, alphabet):
        """For small n visit entire group elements with every next letter.

        This finite construction does not give the polynomial estimate.
        """
        word = []
        for table in product(self.perms, repeat=alphabet):
            todo = deque([self.unit])
            paths = {self.unit: []}
            while todo:
                x = todo.popleft()
                for a, g in enumerate(table):
                    y = self.m[x][g]
                    if y not in paths:
                        paths[y] = paths[x] + [a]
                        todo.append(y)
            seen = set()
            v = self.unit
            for a in word:
                seen.add((v, a))
                v = self.m[v][table[a]]
            for target in paths:
                for a, g in enumerate(table):
                    if (target, a) not in seen:
                        bridge = next(x for x in paths if self.m[v][x] == target)
                        word.extend(paths[bridge])
                        word.append(a)
                        v = self.m[target][g]
            seen = set()
            v = self.unit
            for a in word:
                seen.add((v, a))
                v = self.m[v][table[a]]
            assert len(seen) == len(paths)*alphabet
        return word

    def check_hall(self):
        """After Z, verify equality with the chosen permutation at every step."""
        Z = self.coverage(2)*self.n
        for table in product(self.inside, repeat=2):
            start = self.evaluate(Z, table)
            todo, seen = [start], {start}
            while todo:
                x = todo.pop()
                for a in table:
                    y = self.m[x][a]
                    assert y == self.m[x][self.inside[a]]
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
        print(f"n={self.n} Hall pairs={len(self.inside)**2}")

    def check_binary(self, f):
        n = self.n
        steps = [(list(map(int, f[i+2][:-2])), list(map(int, f[i][-2:] + f[i-1])))
                 for i in range(2, 2*n+1, 2)]
        for table in product(range(len(self.m)), repeat=2):
            w = table[0]
            for next_word, long_gap in steps:
                v = self.evaluate(next_word, table)
                r = self.ranks[v]
                assert r <= self.ranks[w]
                if r == 0:
                    break
                if r == self.ranks[w]:
                    for gap in ([0, 1], [1, 0], long_gap):
                        assert self.ranks[self.m[self.evaluate(gap, table, w)][w]] == r
                    break
                w = v
            else:
                raise AssertionError("Expected zero or an equal pair of ranks")
        print(f"n={n} rank checks={len(self.m)**2}")

    def check_return(self, alphabet):
        Z = self.coverage(alphabet+1)*self.n
        different = 0
        for table in product(range(len(self.m)), repeat=alphabet):
            gaps = table + (self.unit,)
            w = self.unit
            for _ in range(self.n):
                old = w
                for a in gaps:
                    w = self.m[self.m[w][a]][old]
            e = self.evaluate(Z, [self.m[a][w] for a in gaps], w)
            different += self.m[e][e] != e
            if self.n == alphabet == 2 and table[0] == self.unit and table[1] in self.perms:
                assert e == table[1]  # Includes the transposition in Section 6.
            F = self.families[e]
            for a in gaps:
                step = self.m[a][e]
                assert {self.functions[step][x] for x in F} == F
                v = e
                for _ in range(self.exponent):
                    v = self.m[v][step]
                assert v == e
        print(f"n={self.n} m={alphabet} return checks={len(self.m)**alphabet} "
              f"non-idempotent={different}")


if __name__ == "__main__":
    fib = fibonacci()
    print("Fibonacci factors through index 26")
    for degree in (2, 3):
        tables = Tables(degree)
        tables.check_binary(fib)
        tables.check_hall()
        tables.check_return(2)
        if degree == 2:
            tables.check_return(3)
