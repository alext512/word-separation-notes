"""Check full rank, permutation tests and short substitutes in degrees through four."""
from collections import Counter
from itertools import permutations, product
from random import Random

from tables import identity, mul, power, table
from tables import add, join, union


def pack(rows, n):
    return sum(x << (n*i) for i, x in enumerate(rows))


def row_actions():
    stats = Counter()
    # The family is allowed to contain unused rows.  Omit the fixed zero
    # row.  Include every length-r tuple of possibly duplicate rows.
    for n in (1, 2, 3):
        nr = 1 << (n*n)
        arr = [table(n, x) for x in range(nr)]
        # A family is permuted exactly when it is a union of cycles
        # of the subset action.  Work with the families directly.
        fams = {tuple(sorted(set(b)-{0})) for b in arr} - {()}
        keep = {f: [fam for fam in fams if tuple(sorted(mul(fam, f))) == fam]
                for f in arr}
        cache = {}
        for c in arr:
            groups = {}
            for g in arr:
                for fam in keep[mul(g, c)]:
                    groups.setdefault(fam, []).append(g)
            for fam, viable in groups.items():
                if add(*viable) == ((1 << n)-1,)*n:
                    cache[c, fam] = viable
        verified = set()
        for b in arr:
            fam = tuple(sorted(set(b)-{0}))
            for a in arr:
                c = mul(a, b)
                if (c, fam) not in cache:
                    continue
                live = union(a)
                r = tuple(sorted(set(x for i, x in enumerate(b)
                                     if live >> i & 1 and x)))
                l = tuple(sum(1 << j for j, y in enumerate(r)
                              if any(row >> i & 1 and x == y
                                     for i, x in enumerate(b))) for row in a)
                assert mul(l, r) == c
                assert all(not (x != y and x & y == x) for x in fam for y in r)
                if (r, l, fam) not in verified:
                    verified.add((r, l, fam))
                    inner = [join(r, g, l) for g in cache[c, fam]]
                    assert all(sorted(k) == list(identity(len(r))) for k in inner)
                    assert add(*inner) == ((1 << len(r))-1,)*len(r)
                    stats["distinct letter checks"] += len(inner)
                stats["factor pairs"] += 1
                stats["letter checks"] += len(cache[c, fam])
                stats["duplicates"] += len(fam) < len([x for x in b if x])
                stats["unused"] += fam != r
                stats["two labels"] += len(r) == 2
    print("Row actions", dict(stats))


def small_rank(u):
    # Three distinct nonempty rows have Boolean rank 2 iff one
    # is the union of the other two.  At rank 1 all agree.
    s = set(u)-{0}
    assert len(s) <= 3
    if len(s) == 3 and any(x | y == z for x, y, z in permutations(s)):
        return 2
    return len(s)


def full_rank():
    stats = Counter()
    for n in (1, 2, 3):
        arr = [table(n, x) for x in range(1 << (n*n))]
        # Testing (gh)^6 includes (gg)^6. Power six lies in the same
        # stable range, and it has the same value as power twelve.
        assert all(power(f, 6) == power(f, 12) for f in arr)
        ps = set(permutations(identity(n)))
        live = [f for f in arr if small_rank(power(f, 6)) == n]
        for q in live:
            gs = [g for g in live if small_rank(power(mul(g, q), 6)) == n]
            covers = add(*gs) == ((1 << n)-1,)*n
            assert covers == (q in ps)
            stats["excluded" if not covers else "permutation"] += 1
            stats["candidate pairs"] += len(live)
    print("Small full rank", dict(stats))


def binary():
    n = 3
    arr = tuple(table(n, x) for x in range(512))
    p = tuple(tuple(pack(mul(x, y), n) for y in arr) for x in arr)
    pw = tuple(pack(power(x, 6), n) for x in arr)
    one = pack(identity(n), n)
    ps = [set(permutations(identity(s))) for s in range(4)]
    rank = [small_rank(x) for x in arr]
    certificates = [[] for _ in arr]
    # At inner dimension 3 both factors have to be permutations.
    for s in (1, 2):
        for l in product(range(1 << s), repeat=n):
            for r in product(range(1 << n), repeat=s):
                if mul(r, l) in ps[s]:
                    c = pack(mul(l, r), n)
                    assert rank[c] == s
                    certificates[c].append(sum(
                        1 << g for g, u in enumerate(arr)
                        if join(r, u, l) in ps[s]))
    perm3 = sum(1 << pack(f, n) for f in ps[3])
    for f in ps[3]:
        certificates[pack(f, n)].append(perm3)
    sizes = Counter()
    early = Counter()
    # H consists of (gh)^6 for every ordered pair of the seven gaps,
    # including identity and all words of lengths 1,2.  Use three rounds.
    for a in range(512):
        for b in range(512):
            gs = (one, a, b, p[a][a], p[a][b], p[b][a], p[b][b])
            if union(gs) != 511:
                continue
            have = sum(1 << g for g in set(gs))
            m = one
            first = None
            for step in (1, 2, 3):
                # Spell the prescription M g_1 M ... M g_t M.
                u = tuple(p[g][m] for g in gs)
                for x in u:
                    mid = p[x]
                    for y in u:
                        m = p[m][pw[mid[y]]]
                        if m == 0:
                            break
                    if m == 0:
                        break
                works = m == 0 or any(have & allowed == have
                                      for allowed in certificates[m])
                if works and first is None:
                    first = step
                if first is not None:
                    assert works
            assert first is not None
            sizes[rank[m]] += 1
            early[first] += 1
    length = 0
    for _ in range(3):
        length = (2*6*49+1)*length + 2*6*7*(0+1+1+2+2+2+2)
    print("Three states", "length", length,
          "rank", dict(sizes), "round", dict(early))
    # A shorter-rank product at a longer gap.
    j = (7, 7, 7)
    a = (2, 4, 0)
    assert all(join(j, power(a, k), j) == j for k in range(3))
    assert join(j, power(a, 3), j) == (0, 0, 0)


def rotations():
    stats = Counter()
    for n in range(2, 5):
        seq = Random(82915+n).choices(range(n), k=256)
        shifts = [identity(n)[i:]+identity(n)[:i] for i in range(n)]
        ps = set(permutations(identity(n)))
        def low(rows):
            active = set(rows)-{0}
            if n < 4:
                return len(active) <= 1
            if len(active) <= 2:
                return True
            return len(active) == 3 and small_rank(active) == 2

        worst = 0
        for x in product(range(1 << n), repeat=n):
            if x in ps:
                # The full product then lies in the same group.
                stats["permutation"] += 1
                continue
            now = x
            for i, t in enumerate(seq):
                if low(now):
                    break
                now = mul(now, x[t:]+x[:t])
            assert low(now)
            worst = max(worst, i)
            stats["at most half rank"] += 1
        stats["last index n="+str(n)] = worst
    print("Rotation test", dict(stats))


if __name__ == "__main__":
    full_rank()
    rotations()
    binary()
    row_actions()
