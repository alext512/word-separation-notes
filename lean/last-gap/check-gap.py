"""Independent finite tests for last-gap. Python 3.11+ standard library.

Run from anywhere. No files are read or written. The tests use literal
word slices and exhaustive small traces. They do not execute the Lean code.
"""
from __future__ import annotations

from collections import Counter
from itertools import product, combinations
from math import lcm


def require(test, *context):
    if not test:
        raise AssertionError(context)


def words(n):
    return ["".join(w) for w in product("01", repeat=n)]


def short(w, k):
    return any(w[j:] == w[:-j] for j in range(1, k))


def marker():
    checked = late = 0
    for n in range(1, 9):
        for x, y in combinations(words(n), 2):
            i = next(i for i, t in enumerate(zip(x, y)) if t[0] != t[1])
            for k in range(1, 5):
                checked += 1
                if i < 2*k:
                    continue
                late += 1
                a, b = (s[i-2*k+1:i+1] for s in (x, y))
                require(not (short(a, k) and short(b, k)), k, a, b)
                w = b if short(a, k) else a
                records = [[0] + [j for j in range(2*k, n+1) if z[j-2*k:j] == w]
                           for z in (x, y)]
                require(records[0] != records[1])
                for r in records:
                    require(all(b-a >= k for a, b in zip(r, r[1:])))
    print("Marker checks, pairs reaching the marker branch", checked, late)


def reader():
    cases = edges = joins = 0
    inputs = [x for i in range(8) for x in words(i)]
    for m in range(1, 5):
        for w in words(m):
            for p in range(1, 5):
                for mask in range(1 << p):
                    names = {i+1 for i in range(p) if mask >> i & 1}
                    def key(x):
                        for j in range(m-1, 0, -1):
                            phase = 1 + (len(x)+m-j) % p
                            if x.endswith(w[:j]) and phase in names:
                                return j, phase
                        return 0, len(x) % p
                    delta = {}
                    for x in inputs:
                        for b in "01":
                            z = x + b
                            phase = 1 + len(z) % p
                            report = phase if z.endswith(w) and phase in names else None
                            move = key(x), b
                            effect = key(z), report
                            if move in delta:
                                joins += 1
                            require(delta.setdefault(move, effect) == effect,
                                    p, w, mask, x, b, delta[move], effect)
                            edges += 1
                    require(len(delta) <= 2*(p+(m-1)*len(names)))
                    cases += 1
    print("Filtered readers, bit updates, repeated state/input checks", cases, edges, joins)


def clocks():
    pool = []
    common = 1
    checks = 0
    for d in range(1, 130):
        v = lcm(common, d)
        w = (v//common-1).bit_length()
        pool.extend([d]*w)
        common = v
        require(2**d <= (d+1)*common)
        if d % 2 == 0:
            require(len(pool) >= d//2-1)
        if d in (4, 8, 16, 32, 64, 128):
            for x in range(1, 4097):
                bad = sum(x % j == 0 for j in pool)
                require(2**bad <= x*x, d, x, bad)
                checks += 1
    require(all(i in pool for i in (4, 8, 9, 25, 27, 49, 125)))
    print("LCM divisor bounds, pool size through 129", checks, len(pool))


def gates(probes):
    zero = tuple((0,)*len(probe) for probe in probes)
    alphabet = {a for probe in probes for a, _, _ in probe}
    def apply(q, letter):
        out = []
        for probe, values in zip(probes, q, strict=True):
            nums = list(values)
            for i, (a, r, right) in enumerate(probe):
                old = nums[i]
                nums[i] += letter == a
                if not (old >= r if right else nums[i] < r):
                    break
            out.append(tuple(nums))
        return tuple(out)
    return zero, alphabet, apply


def trace(sequence, zero, apply):
    q = zero
    changed = []
    for t, letter in sequence:
        z = apply(q, letter)
        if z != q:
            changed.append((t, letter))
        q = z
    return changed

class Monitor:
    """Compare complete permutations, live suffixes and a direct interval scan."""

    def __init__(self, p, probes, pattern, clocks):
        self.p, self.pattern, self.s = p, pattern, len(pattern)
        self.zero, self.names, self.apply = gates(probes)
        self.mu, self.want = zip(*clocks, strict=True)
        self.cells = [(j, r) for j, k in enumerate(self.mu) for r in range(k)]
        self.source, self.sink = (0, 0), (self.s, 0)
        self.changes = []
        u = self.zero
        for j in range(self.s+1):
            guards = {a for a in self.names if self.apply(u, a) != u}
            self.changes.append(guards)
            if j:
                require(pattern[j-1] in guards)
            if j < self.s:
                require(pattern[j] in guards)
                u = self.apply(u, pattern[j])
        self.moves = {a: self.compile(a) for a in list(self.names) + [None]}

    def compile(self, letter):
        legal = {}
        for j, r in self.cells:
            t = (r+1) % self.mu[j]
            if j < self.s and letter == self.pattern[j] and t == self.want[j]:
                legal[j, r] = (j+1, 0)
            if 0 < j < self.s and letter not in self.changes[j]:
                require((j, r) not in legal)
                legal[j, r] = (j, t)
        require(len(set(legal.values())) == len(legal))
        require(self.source not in legal.values())
        origins = sorted(set(self.cells)-set(legal))
        holes = sorted(set(self.cells)-set(legal.values()))
        result = []
        for targets in (holes, holes[::-1]):
            step = legal | dict(zip(origins, targets, strict=True))
            require(set(step.values()) == set(self.cells))
            result.append(step)
        return legal, result

    def suffix(self, visits, t):
        """No transition or permutation table is used for this calculation."""
        expected = Counter({self.source: 1})
        ends = []
        for i in range(len(visits)):
            changed = trace(visits[i:], self.zero, self.apply)
            j = len(changed)
            if not j or visits[i] != changed[0] or j > self.s:
                continue
            if [x[1] for x in changed] != self.pattern[:j]:
                continue
            if any((changed[k][0]-changed[k-1][0]) % self.mu[k] != self.want[k]
                   for k in range(1, j)):
                continue
            if j < self.s:
                expected[j, (t-changed[-1][0]) % self.mu[j]] += 1
            elif changed[-1][0] == t:
                ends.append(visits[i][0])
        require(max(expected.values()) == 1 and len(ends) <= 1)
        return expected, ends

    def run(self, times, length):
        direct = []
        visits = []
        init = [(c, c == self.source, 0) for c in self.cells]
        tokens = [init, init]
        paper = init
        nonchanges = invisible = 0
        for t in range(length+1):
            letter = None
            if t in times:
                a = 0 if t == 0 else t % self.p + 1
                visits.append((t, a))
                if a in self.names:
                    letter = a
                    if any(a not in guard for guard in self.changes[1:-1]):
                        nonchanges += 1
                else:
                    invisible += 1
            active, new = self.suffix(visits, t)
            if new:
                direct.append((new[0], t))
            legal, perms = self.moves[letter]
            for k, perm in enumerate(perms):
                updated = []
                for c, alive, score in tokens[k]:
                    dest = perm[c]
                    valid = alive and c in legal
                    nxt = dest == self.source or (valid and dest != self.sink)
                    updated.append((dest, nxt, score + (valid and dest == self.sink)))
                tokens[k] = updated
                require(Counter(c for c, a, _ in updated if a) == active, t, times)
                require(sum(v for _, _, v in updated) == len(direct), t, times)
            # Paper convention. Between retained reports, tick the clock
            # while leaving even the sink flag alone until a report arrives.
            following = []
            for (j, r), alive, score in paper:
                if letter is None:
                    dest = j, (r + int(t != 0)) % self.mu[j]
                    nxt = alive
                else:
                    # At time zero use preimages under the tick.
                    origin = j, (r - int(t == 0)) % self.mu[j]
                    dest = perms[0][origin]
                    nxt = dest == self.source or (alive and origin in legal)
                    score += nxt and dest == self.sink
                following.append((dest, nxt, score))
            paper = following
            require(sum(v for _, _, v in paper) == len(direct))
        overlap = any(b[0] <= a[1] for a, b in zip(direct, direct[1:]))
        return len(direct), overlap, invisible, nonchanges


def tokens():
    instances = checks = hits = overlap = hidden = guards = 0
    streams = [{0} | {t for t in range(1, 8) if mask >> (t-1) & 1} for mask in range(128)]
    for p, probes in [
            (1, [[(1, 1, False)]]),
            (2, [[(0, 1, True)], [(1, 1, True)]]),
            (3, [[(1, 2, False), (2, 1, True)], [(3, 1, True), (2, 2, True)]]),
            (4, [[(0, 1, True), (3, 1, True), (4, 1, True)],
                 [(2, 2, False), (1, 1, True)]]),
    ]:
        zero, _, apply = gates(probes)
        patterns = {}
        for times in streams:
            reports = [(t, 0 if not t else t % p + 1) for t in sorted(times)]
            for i in range(len(reports)):
                for j in range(i+1, min(len(reports), i+5)+1):
                    r = trace(reports[i:j], zero, apply)
                    if not r or r[0] != reports[i] or r[-1] != reports[j-1]:
                        continue
                    pat = tuple(a for _, a in r)
                    patterns.setdefault(pat, [t for t, _ in r])
        for pat, witness in sorted(patterns.items()):
            for mode in range(3 if len(pat)>1 else 1):
                clocks = [(1, 0)]
                for i in range(1, len(pat)):
                    mu = 1 if mode == 0 else 2+i%3
                    clocks.append((mu, (witness[i]-witness[i-1]+mode//2) % mu))
                test = Monitor(p, probes, list(pat), clocks+[(1, 0)])
                instances += 1
                for times in streams:
                    score, joint, ignored, changes = test.run(times, 8)
                    checks += 1
                    hits += score
                    overlap += joint
                    hidden += ignored
                    guards += changes
    require(all((hits, overlap, hidden, guards)))
    print("Timer plans, streams per plan, stream/plan checks", instances, len(streams), checks)
    print("Intervals, cases with overlap, ignored reports, internal guard cases",
          hits, overlap, hidden, guards)

def transition_table(w, monitor, i, q):
    """Build reachable states of a single-token DFA using representatives."""
    def reader_key(z):
        for j in range(len(w)-1, 0, -1):
            phase = (len(z) + len(w)-j) % monitor.p + 1
            if phase in monitor.names and z.endswith(w[:j]):
                return j, phase
        return 0, len(z) % monitor.p

    def advance(tok, signal):
        c, live, score = tok
        legal, (perm, _) = monitor.moves[signal if signal in monitor.names else None]
        d = perm[c]
        passing = live and c in legal
        good = d == monitor.source or (passing and d != monitor.sink)
        return d, good, (score + (passing and d == monitor.sink)) % q

    start = reader_key(""), advance((i, i == monitor.source, 0), 0)
    queue = [start]
    rep = {start: ""}
    delta = {}
    for z in queue:
        for a in "01":
            y = rep[z]+a
            r = len(y)%monitor.p+1 if y.endswith(w) else None
            successor = reader_key(y), advance(z[1], r)
            delta[z, a] = successor
            if successor not in rep:
                rep[successor] = y
                queue.append(successor)
    require(len(queue) * 2 == len(delta))
    require(len(queue) <= (monitor.p+len(w)*len(monitor.names))*len(monitor.cells)*2*q)
    return start, delta


def witness():
    # Both inputs have three occurrences, with the same phase at all
    # three. Only the time-gap test distinguishes their repeated pattern.
    x, y = "1010100000", "1000100010"
    w = "10"
    example = Monitor(2, [[(1, 1, True)]], [1, 1], [(1, 0), (3, 2), (1, 0)])
    def times(s):
        return {0} | {j for j in range(len(w), len(s)+1) if s[j-len(w):j] == w}
    require(times(x) == {0, 2, 4, 6})
    require(times(y) == {0, 2, 6, 10})
    require(example.run(times(x), len(x))[:2] == (2, True))
    require(example.run(times(y), len(y))[:2] == (0, False))
    tables = [transition_table(w, example, i, 3) for i in example.cells]
    def terminal(s, table):
        z, delta = table
        for bit in s:
            z = delta[z, bit]
        return z[1][-1]
    matches = 0
    for n in range(11):
        for u in words(n):
            direct, *_ = example.run(times(u), n)
            observed = sum(terminal(u, table) for table in tables)
            require((direct-observed) % 3 == 0, u, direct, observed)
            matches += 1
    selected = next(table for table in tables if terminal(x, table) != terminal(y, table))
    accepting = {s for s, _ in selected[1] if s[1][-1] == terminal(x, selected)}
    def accepts(s):
        z, delta = selected
        for bit in s:
            z = delta[z, bit]
        return z in accepting
    require(accepts(x) and not accepts(y))
    print("Explicit DFA states, final states, all-token word checks",
          len(selected[1])//2, len(accepting), matches)


def parameters():
    trials = list(range(1, 5001))
    trials.extend(2**j + u for j in range(13, 513) for u in (-1, 0, 1))
    for n in trials:
        e = (2*n+1).bit_length()
        lo, hi = 0, 1
        while hi**4*e < n:
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**4*e < n:
                lo = mid
            else:
                hi = mid
        k = hi
        price = (44*k*e**2 + 2*k*808*e**2) * (837*e**2 * 2 * (8*e+4))
        require((k-1)**4*e < n <= k**4*e <= 16*n)
        require(2**(e-1) < 2*(n+1) <= 2**e)
        require(price <= 33346080*k*e**5)
        require(price**4 <= 66692160**4*n*e**19)
    print("Integer parameter tests, maximum bit length", len(trials), max(trials).bit_length())


if __name__ == "__main__":
    marker()
    reader()
    clocks()
    tokens()
    witness()
    parameters()
    print("Independent finite checks passed.")
