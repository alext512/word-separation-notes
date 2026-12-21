"""Independent finite tests for the cuts in the paper. Python 3.11+, no packages.

These tests model the indicated local hypotheses. They do not sample the
asymptotic construction or assume a rank bound on the test tables.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


def three_points():
    """Enumerate all pairs of consecutive actions on three points.

    Keep 0 good and 1,2 bad, then interchange their roles. Path triples,
    not multiplication of Boolean matrices, determine all the images.
    """
    triples = tuple(product(range(3), repeat=3))
    # A row code uses bit 3*x+y to represent edge (x,y).
    edges = tuple(tuple((a, b) for a, b in product(range(3), repeat=2)
                        if mask >> (3*a+b) & 1) for mask in range(512))
    outgoing = tuple(tuple(tuple(c for j, c in g if j == b) for b in range(3)) for g in edges)
    total = Counter()
    for bad in (frozenset({1, 2}), frozenset({0})):
        def is_good(x):
            return x not in bad
        good = sum(1 << x for x in range(3) if is_good(x))
        marks = {}
        for path in triples:
            skipped = sum(1 for x in path if x in bad)
            marks[path] = skipped, tuple(3*t+x for t, x in enumerate(path) if is_good(x))
        for g in edges:
            for h in outgoing:
                total['tables'] += 1
                paths = [(a, b, c) for a, b in g for c in h[b]]
                if any(marks[p][0] == 3 for p in paths):
                    continue
                total['guarded'] += 1
                # A useful cut must recover all endpoints from its good records.
                first = [0]*3
                for a, b in g:
                    first[a] |= 1 << b
                last = [sum(1 << c for c in row) for row in h]
                image = [0]*3 + last + [1, 2, 4]
                rare, partial = set(), set()
                for p in paths:
                    missed, records = marks[p]
                    if missed == 2:
                        rare.update(records)
                    if missed:
                        partial.update(records)
                    image[p[0]] |= 1 << p[2]
                all_outputs = {0, 1, 2, 4}
                for initial in range(8):
                    if (initial & good).bit_count() > 1:
                        continue
                    center, final = 0, 0
                    for a in range(3):
                        if initial >> a & 1:
                            center |= first[a]
                            final |= image[a]
                    if max((center & good).bit_count(), (final & good).bit_count()) > 1:
                        continue
                    total['accepted starts'] += 1
                    all_outputs.add(final)
                    labels = tuple(3*t + (level & good).bit_length()-1
                                   for t, level in enumerate((initial, center, final)) if level & good)
                    reached = 0
                    for i in labels:
                        reached |= image[i]
                    assert reached == final
                    # Check all minimum representations, including ties.
                    for k in range(len(labels)+1):
                        possible = False
                        for witness in combinations(labels, k):
                            result = 0
                            for i in witness:
                                result |= image[i]
                            if result != final:
                                continue
                            possible = True
                            total['minimum '+str(k)] += 1
                            if k == 3:
                                assert set(witness) <= rare
                            if k == 2:
                                assert set(witness) <= partial and set(witness) & rare
                            if k == 1 and final.bit_count() > 1:
                                assert witness[0] in partial
                        if possible:
                            break
                    else:
                        raise AssertionError('missing representation')
                assert len(all_outputs) <= 4 + len(partial) + len(rare)*len(partial) + len(rare)**3
    assert total['tables'] == 2*512**2 and total['minimum 3'] > 0
    print('Three boundaries', sorted(total.items()), flush=True)


def through(start, graph):
    return frozenset(y for x in start for y in graph[x])


def tracks(steps, bad):
    """Keep (end, number of bad visits). Discard paths that die."""
    paths = {(x, int(x in bad)) for x in range(len(steps[0]))}
    for graph in steps:
        paths = {(j, count + int(j in bad)) for x, count in paths for j in graph[x]}
    return max((count for x, count in paths), default=-1)


def layer_test(start, steps, bad):
    for j in range(len(steps)+1):
        if len(start-bad) > 1:
            return None
        if j != len(steps):
            start = through(start, steps[j])
    return start


def eight_points():
    """An example, an exhaustive pattern check and a finite transition test."""
    positions = [set(j for j in range(8) if mask >> j & 1)
                 for mask in range(256) if mask.bit_count() >= 5]
    assert len(positions) == 93
    assert min(len(a & b) for a in positions for b in positions) == 2
    pts = frozenset({0, 1})
    empty = frozenset()
    bad = frozenset({1})
    states = (empty, frozenset({0}), bad, pts)
    relations = tuple(product(states, repeat=2))
    unit = (states[1], states[2])
    swap = unit[::-1]
    near = (unit,)*3 + (swap,) + (unit,)*3
    assert tracks(near, bad) == 4 and layer_test(pts, near, bad) == pts
    assert all(layer_test(x, near, bad) != pts for x in unit)
    # Exhaust every ordered pair of two-point actions, with all sequences
    # of seven choices up to interchanging the two names.
    stats = Counter()
    seen = set()
    for a, b in product(relations, repeat=2):
        for rest in product((a, b), repeat=6):
            steps = (a,) + rest
            if steps in seen:
                continue
            seen.add(steps)
            if tracks(steps, bad) > 3:
                continue
            stats['guarded'] += 1
            rows = tuple(layer_test(x, steps, bad) for x in unit)
            for x in states:
                result = layer_test(x, steps, bad)
                assert result == through(x, rows)
                assert not result or all(rows[y] == result for y in x if rows[y])
            # A connecting action represents S X_i P_0. A visible set may
            # be proper. Test all valid deterministic updates, including sink.
            for link in relations:
                if not any(link):
                    continue
                for visible in states[1:]:
                    if not through(pts, link) <= visible:
                        continue
                    word = {}
                    for x in visible:
                        mid = through(rows[x], link)
                        result = through(mid, rows)
                        ys = [y for y in sorted(mid) if rows[y]]
                        assert all(rows[y] == result for y in ys)
                        word[x] = ys[0] if ys else 2
                        stats['two possible rows'] += len(ys) == 2
                        stats['empty output'] += not result
                    word[2] = 2
                    for start in states:
                        if start <= visible:
                            target = {word[x] for x in start | {2}}
                            lhs = through(through(through(start, rows), link), rows)
                            assert lhs == through(target, rows + (empty,))
                            stats['transitions'] += 1
    assert len(seen) == 16 + 120*(2**7-2)
    assert min(stats[k] for k in ('two possible rows', 'empty output')) > 0
    print('Eight boundaries', len(positions)**2, 'pattern pairs,', len(seen),
          'segments,', sorted(stats.items()), flush=True)


def estimates():
    """Exact arithmetic at selected endpoints. General inequalities are in the paper."""
    count = 0
    for z in (1000, 1001, 2000, 10**4, 10**5, 10**6, 10**7, 10**10, 10**15):
        for r in (z**3-1, z**3, z**3+1):
            # Largest d with (10^6 d)^3 <= r^2 at these endpoints.
            top = z*z//10**6
            while (10**6*top)**3 > r*r:
                top -= 1
            assert (10**6*(top+1))**3 > r*r
            for d in sorted({1, top, max(1, top-1)}):
                if not 1 <= d <= top:
                    continue
                deg = 1 + (10**7*d*d+r-1)//r
                for D, k in ((2*d+1, deg+1), (deg, 2)):
                    H = 10**4*d*D
                    assert 2 <= k <= r
                    assert 21*d*2*(r+H)*16 <= r*r
                    assert r*k > 100*(H+21*d)
                    assert r*k >= 8000*d
                    assert 2*(r+H) <= 3*r or D == 2*d+1
                    assert Q(1, 60)-Q(1, 80) == Q(1, 240)
                    assert Q(r-41*d)+Q(r*k,80) >= Q(r-21*d)+Q(r*k,100)
                    count += 1
    assert Q(2187, 20000)+Q(486, 4000)+Q(6561, 10**18)+Q(2, 100) < Q(1, 2)
    assert Q(1, 3)+Q(1, 2) == Q(5, 6)
    assert Q(1, 3)+3*Q(1, 2) == Q(11, 6)
    print('Exact arithmetic', count, 'degree and score checks', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    estimates()
    eight_points()
    three_points()
