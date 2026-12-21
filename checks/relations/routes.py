"""Finite checks of routing and the two-boundary calculation. Python 3 standard library."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import gcd, lcm
from operator import or_
from random import Random

from inclusion import identity, mul, power, table
from mixing import indices, mass, posets, restrict, stable, trans

rng = Random(489725)


def union(rows):
    return reduce(or_, rows, 0)


def join(*words):
    return reduce(mul, words)


def add(*tables):
    return tuple(map(union, zip(*tables)))


def closure(f):
    ans = add(identity(len(f)), f)
    while True:
        t = mul(ans, ans)
        if ans == t:
            return ans
        ans = t


def cycles(a):
    # Find any disjoint cycles until the complement is acyclic.
    remain = (1 << len(a)) - 1
    while remain:
        live = remain
        while live:
            old = live
            live = union(1 << i for i in indices(live) if a[i] & live)
            if live == old:
                break
        if not live:
            break
        i = next(indices(live))
        path = []
        while i not in path:
            path.append(i)
            i = next(indices(live & a[i]))
        loop = path[path.index(i):]
        yield loop
        remain ^= sum(1 << j for j in loop)


def residue_sets(a, v, g):
    seen = [1 << v] + [0]*(g-1)
    queue = [(v, 0)]
    while queue:
        i, c = queue.pop()
        d = (c+1) % g
        for j in indices(a[i] & ~seen[d]):
            queue.append((j, d))
            seen[d] |= 1 << j
    return seen


def powered_rectangles(a, b, step):
    n = len(a)
    out = [0]*n
    active = []
    for loop in cycles(a):
        v, p = loop[0], len(loop)
        g = gcd(p, step)
        assert p == g or p//g > b
        left = residue_sets(trans(a), v, g)
        right = residue_sets(a, v, g)
        for c, s in enumerate(left):
            y = right[-c]
            for i in indices(s):
                out[i] |= y
            if g < p:
                active.append((s, y))
    assert len(active) <= n//b
    return tuple(out), active


def transfers():
    counts = Counter()
    for n in range(1, 21):
        if n < 4:
            pool = [table(n, i) for i in range(1 << (n*n))]
            cases = product(pool, pool)
        else:
            def cases_large():
                for t in range(96):
                    order = list(range(n))
                    rng.shuffle(order)
                    a = [1 << j for j in order]
                    if t % 3:
                        for _ in range(t % n):
                            x = rng.randrange(n)
                            a[x] |= 1 << rng.randrange(n)
                            if rng.randrange(3) == 1:
                                a[rng.randrange(n)] = 0
                    b = tuple(1 << rng.randrange(n) for _ in range(n))
                    yield tuple(a), b
            cases = cases_large()
        cache = {}
        for a, end in cases:
            b = 1 if n < 4 else rng.randrange(1, 1+n//2)
            if (a, b) not in cache:
                step = 1
                for p in range(2, b+1):
                    i = p
                    while i*p <= n:
                        i *= p
                    step = lcm(step, i)
                step *= 10007
                overall, active = powered_rectangles(a, b, step)
                start = power(a, step)
                letters = [start]
                for _ in range(1, n):
                    letters.append(mul(letters[-1], start))
                assert add(*letters) == overall
                cover = list(start)
                for x, y in active:
                    for i in indices(x):
                        cover[i] |= y
                assert tuple(cover) == overall
                cache[a, b] = start, overall, len(active)
            start, overall, h = cache[a, b]
            cheap = closure(mul(start, end))
            target = closure(mul(overall, end))
            one = mul(overall, end)
            reach = cheap
            k = 0
            while reach != target:
                reach = add(reach, join(reach, one, cheap))
                k += 1
                assert k <= h
            counts['exhaustive' if n < 4 else 'sample'] += 1
            counts['nontrivial'] += k > 0
            counts['max special'] = max(k, counts['max special'])
    # Force one exceptional letter on each of many distinct orbits.
    for h in range(1, 11):
        n = 3*h
        a = tuple(1 << (3*(i//3) + (i+1) % 3) for i in range(n))
        end = tuple((1 << ((i+1) % n)) if i % 3 == 2 else 0 for i in range(n))
        first = mul(power(a, 100000), end)
        all_edges = add(*(mul(power(a, 100000*j), end) for j in range(1, 4)))
        cheap = closure(first)
        reach = cheap
        for j in range(h):
            if j+1 < h:
                assert not (reach[0] >> (3*j+3) & 1)
            reach = add(reach, join(reach, all_edges, cheap))
            assert reach[0] >> ((3*j+3) % n) & 1
        counts['forced stages'] += h-1
    print('rectangle and route tests', dict(counts))


def shortened_cover():
    counts = Counter()
    for n in (2, 3, 4, 5, 6):
        w = 4*n*n
        zero = (0,)*n
        cover = [tuple((1 << j) if k == i else 0 for k in range(n))
                 for i in range(n) for j in range(n)]
        for t in range(380):
            def sparse():
                return tuple(sum(1 << i for i in range(n) if rng.random() < 1.4/n)
                             for j in range(n))
            u, e, v = sparse(), sparse(), sparse()
            f = join(u, e, v)
            d, _, fw = stable(f, w)
            if not d:
                counts['empty'] += 1
                assert fw == zero
                continue
            live_joins = [z for z in cover if
                          any(e[i] and row & union(e) for i, row in enumerate(z))]
            new = [join(fw, u, z, v, fw) for z in live_joins]
            small = [restrict(z, d) for z in new]
            assert add(*small) == ((1 << len(d))-1,)*len(d)
            p = power(f, lcm(*range(1, n+1))*(2*w+1))
            for _ in range(4):
                ids = [rng.randrange(len(new)) for _ in range(5)]
                full = join(*(new[i] for i in ids))
                reduced = join(*(small[i] for i in ids))
                rows = tuple(sum(1 << j for j, x in enumerate(d) if a >> x & 1)
                             for a in p)
                cols = tuple(p[x] for x in d)
                assert join(rows, reduced, cols) == full
                counts['recovered'] += 1
            counts['shortened'] += 1
            counts['proper compression'] += len(d) < n
    print('cover compression', dict(counts))


def stopping():
    # Exact integer probabilities for all labeled three-point binary covers.
    r, k, length = 3, 5, 67
    full = (1 << r)-1
    den = length << (length-1)
    transmaps = []
    for mask in range(1 << (r*r)):
        f = table(r, mask)
        transmaps.append(mul(tuple(range(1 << r)), f))
    stats = Counter()
    worst = (0, None)
    for colors in product((1, 2, 3), repeat=r*r):
        a, b = [transmaps[sum(1 << i for i, t in enumerate(colors) if t & bit)]
                for bit in (1, 2)]
        sums = []
        survival = []
        for x in range(r):
            states = [0]*(1 << r)
            states[1 << x] = 1 << (length-1)
            total = [0]*(1 << r)
            for h in range(length):
                if h == k:
                    survival.append((1 << (length-1))-states[0])
                after = [0]*(1 << r)
                for i, count in enumerate(states):
                    if count:
                        total[i] += count
                        after[a[i]] += count >> 1
                        after[b[i]] += count >> 1
                states = after
            assert sum(total) == den
            sums.append([sum(y for i, y in enumerate(total) if i & j)
                         for j in range(full+1)])
        for j in range(1, full+1):
            high = max(t[j] for t in sums)
            for x in range(r):
                # Multiply (4) by den * 2^(length-1).
                short = survival[x]*high-(sums[x][j] << (length-1))
                assert short <= (den << (length-1-k)) + (k << (2*length-2))
                if short > worst[0]:
                    worst = short, (colors, j, x)
                stats['targets'] += 1
                stats['needs tolerance'] += short > 0
        stats['tables'] += 1
    print('stopping', dict(stats), 'max additive gap',
          round(worst[0]/(den << (length-1)), 7), 'at', worst[1])


@lru_cache(maxsize=16384)
def match(f):
    n = len(f)
    used = {}
    def place(i, seen):
        for j in indices(f[i]):
            if j in seen:
                continue
            seen.add(j)
            if j not in used or place(used[j], seen):
                used[j] = i
                return True
        return False
    for i in range(n):
        place(i, set())
    result = [-1]*n
    for j, i in used.items():
        result[i] = j
    return tuple(result)


def layers():
    counts = Counter()
    for s in posets(6):
        base = tuple(x.bit_count() for x in s)
        if max(base) == 1:
            continue
        n = len(s)
        for t in range(3):
            pi = list(range(n))
            rng.shuffle(pi)
            sh = tuple(1 << j for j in pi)
            f = mul(s, sh)
            g = tuple(rng.randrange(1 << n) for _ in range(n))
            for z, m in ((f, g), (trans(f), trans(g))):
                w = mul(m, z)
                prod = mul(z, w)
                matching = match(w)
                for i, row in enumerate(z):
                    saved = sum(matching[j] >= 0 for j in indices(row))
                    pivot = pi[i] if z is f else pi.index(i)
                    assert row >> pivot & 1
                    gain = max([0]+[z[j].bit_count()-row.bit_count()
                                    for j in indices(m[pivot])])
                    layers = sum(any(z[j].bit_count() >= a for j in indices(m[pivot]))
                                 for a in range(row.bit_count()+1, n+1))
                    assert layers == gain and prod[i].bit_count() >= saved+layers
                    counts['positive gain'] += gain > 0
                    counts['lost and gained'] += gain > 0 and saved < row.bit_count()
                    counts['rows'] += 1
    print('level sums', dict(counts))


def score():
    # Direct evaluation of actual triple-block scores including repeated starts.
    counts = Counter()
    r, x, y, z = 6, 2, 1, 4
    for mode in range(3):
        q = list(identity(r))
        q[x] |= (1 << y) | (1 << z)
        q = tuple(q)
        words = []
        for i in range(5):
            f = [1 << ((j+i+1) % r) for j in range(r)]
            f[(x-i) % r] |= 1 << x
            if mode:
                f[i] = 0
            if mode == 2:
                f[5] = 1 << ((i+1) % r)
            words.append(tuple(f))
        for w in product(words, repeat=6):
            triples = [join(w[j], q, w[j+1]) for j in range(0, 6, 2)]
            full = join(*triples)
            paid = 0
            seen = set()
            p = identity(r)
            for i, t in enumerate(triples):
                pre = match(p)
                post = match(reduce(mul, triples[i+1:], identity(r)))
                proposed = {j for j, a in enumerate(pre) if a >= 0 and
                            w[2*i][a] & (1 << x)}
                counts['multiple'] += len(proposed) > 1
                counts['stale'] += bool(proposed & seen)
                fresh = proposed - seen
                seen |= proposed
                tail = match(w[2*i+1])
                if all(tail[j] >= 0 and post[tail[j]] >= 0 for j in (y, z)):
                    a, b = post[tail[y]], post[tail[z]]
                    assert a != b
                    for start in fresh:
                        assert full[start] >> a & full[start] >> b & 1
                    paid += len(fresh)
                elif fresh:
                    counts['failed fresh'] += 1
                p = mul(p, t)
            assert mass(full) >= sum(bool(row) for row in full) + paid
            counts['scored starts'] += paid
            counts['trials'] += 1
    print('fresh proposals', dict(counts))


def simulation():
    counts = Counter()
    for r in range(4, 9):
        for t in range(160):
            # Two sorts of states. A cut with no B-to-B edge, and possibly
            # no good endpoint on a prefix. Search the actual subset orbits.
            good = rng.randrange(1, r)
            mask = (1 << good)-1
            universe = (1 << r)-1
            bad = mask ^ universe
            hidden = (1 << (r-1)) if t % 3 == 0 else 0
            def sparse():
                return (1 << rng.randrange(good)) if rng.randrange(3) else 0
            def make():
                return tuple(sparse() | (rng.getrandbits(r) & bad if i < good else 0)
                             for i in range(r))
            def step():
                # Good states may have many other successors, but only
                # one route among the good states is needed here.
                if t % 5 == 0:
                    return make()
                return tuple((1 << rng.randrange(good)) |
                             (rng.getrandbits(r) & bad) if i < good else 0
                             for i in range(r))
            v = tuple(row & ~hidden for row in make())
            inputs = [step(), step()]
            def image(a, f):
                return union(f[i] for i in indices(a))
            all_states = set(identity(r)[i] for i in range(r) if not (hidden >> i & 1))
            stack = list(all_states)
            reached = set()
            ok = True
            while stack and ok:
                current = stack.pop()
                for f in inputs:
                    before = image(current, f)
                    after = image(before, v)
                    if max((before & mask).bit_count(), (after & mask).bit_count()) > 1:
                        ok = False
                        break
                    encoded = (before & mask, after & mask)
                    assert (image(encoded[0], v) & bad) | encoded[1] == after
                    assert not (after & hidden)
                    reached.add(after)
                    if after not in all_states:
                        stack.append(after)
                        all_states.add(after)
            if not ok:
                counts['rejected rows'] += 1
                continue
            assert len(reached) <= (r+1)**2
            assert len(all_states)+1 <= 4*r*r
            counts['closed'] += 1
            counts['multivalued'] += any(a.bit_count() >= 2 for a in reached)
            counts['only exceptional'] += any(a and not a & mask for a in reached)
            # Compile both deterministic letters and compare each row.
            states = sorted(all_states)
            dfa = [[states.index(image(image(a, f), v)) for a in states] for f in inputs]
            starts = [i for i in range(r) if not hidden >> i & 1]
            for bits in product(range(2), repeat=5):
                direct = identity(r)
                curr = [states.index(1 << i) for i in starts]
                for b in bits:
                    direct = join(direct, inputs[b], v)
                    curr = [dfa[b][i] for i in curr]
                assert [states[q] for q in curr] == [direct[i] for i in starts]
                counts['full rows'] += len(starts)
    print('cut simulation', dict(counts))


if __name__ == '__main__':
    transfers()
    shortened_cover()
    stopping()
    layers()
    score()
    simulation()
