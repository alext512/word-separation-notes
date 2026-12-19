"""Independent finite example for reversal. No Lean objects or library imports."""
from fractions import Fraction
from hashlib import sha256
from itertools import product


def require(test, label):
    if not test:
        raise ValueError(label)


# k=6, t=6 for n=2. Bound log 2 by the positive 2*atanh(1/3) series.
k = t = 6
x = Fraction(1, 3)
lower = 2 * (x + x**3 / 3)
upper = lower + 2 * x**5 / (5 * (1 - x**2))
r = 59
require(r - 1 < 84 * lower < 84 * upper < r, "ceiling")
choices = ["1" + "".join(inner) + "1" for inner in product("01", repeat=4)]
data, switch = "111101", "100101"
require(data in choices and switch in choices and data[1] == "1" and switch[1] == "0", "bits")
tag = ("1" + "0"*(t + 1) + "101", "1" + "0"*(t + 2) + "11")


def segment(s):
    return s + "1" + "0"*t


def reader(w):
    # Read the reversed input directly. Skip k-1 further bits for a test.
    failed = False
    zero = 0
    skip = 0
    for bit in reversed(w):
        if skip:
            skip -= 1
            if skip == 0:
                failed = bit == "0"
            continue
        if bit == "0":
            zero = min(t + 2, zero + 1)
            continue
        if zero == t and not failed:
            skip = k - 1
        if zero > t:
            if not failed:
                return zero - (t + 1)
            failed = False
        zero = 0
    return (failed, zero, skip)


def action(w, table):
    def end(i):
        for b in w:
            i = table[b][i]
        return i
    return tuple(end(i) for i in range(len(table["0"])))


def tables(n):
    letters = list(product(range(n), repeat=n))
    for f, g in product(letters, repeat=2):
        yield {"0": f, "1": g}


def relation_tables(n):
    # A row is the bit mask of successors. Determinize only for evaluation.
    letters = []
    for rows in product(range(1 << n), repeat=n):
        images = []
        for mask in range(1 << n):
            out = 0
            for i, row in enumerate(rows):
                if mask & (1 << i):
                    out |= row
            images.append(out)
        letters.append(images)
    for f, g in product(letters, repeat=2):
        yield {"0": f, "1": g}


def short_costs(L):
    # One-state NFAs can separate words with different letter sets.
    # Record all pairs distinguishable from any singleton start.
    words = ["".join(w) for w in product("01", repeat=L)]
    size = len(words)
    allpairs = (1 << size)-1
    def neighbors(states, relations):
        out = [0]*size
        families = relation_tables(states) if relations else tables(states)
        for t in families:
            for start in range(states):
                s = 1 << start if relations else start
                values = []
                for w in words:
                    i = s
                    for a in w:
                        i = t[a][i]
                    values.append(i if relations else 1 << i)
                for q in range(states):
                    accept = sum(1 << r for r, v in enumerate(values) if v >> q & 1)
                    if accept == 0 or accept == allpairs:
                        continue
                    rejected = allpairs ^ accept
                    for r, v in enumerate(values):
                        if v >> q & 1:
                            out[r] |= rejected
            if all(g == allpairs ^ (1 << r) for r, g in enumerate(out)):
                break
        return out

    nfa1 = neighbors(1, True)
    det2, nfa2 = neighbors(2, False), neighbors(2, True)
    det3 = neighbors(3, False)
    first, unequal = None, 0
    ordered, either = Fraction(), Fraction()
    for i, u in enumerate(words):
        for j, v in enumerate(words):
            if i == j:
                continue
            require(det3[i] >> j & 1, "no three-state decision")
            D = 2 if det2[i] >> j & 1 else 3
            d = 1 if nfa1[i] >> j & 1 else 2 if nfa2[i] >> j & 1 else 3
            e = 1 if nfa1[j] >> i & 1 else 2 if nfa2[j] >> i & 1 else 3
            require(d <= D and e <= D, "costs")
            require((d == 1) == bool(set(v) - set(u)), "one-state criterion")
            require((e == 1) == bool(set(u) - set(v)), "opposite one-state criterion")
            if d != e and set(u) == set(v):
                unequal += 1
                first = first or (u, v, D, d, e)
            ordered = max(ordered, Fraction(D, d))
            either = max(either, Fraction(D, min(d,e)))
    require(ordered == either, "ordered and either maxima")
    print("L", L, "pairs", size*(size-1), "unequal on common support", unequal,
          "first", first, "common maximum", ordered)
    return unequal, ordered


def check():
    for length, count in enumerate([0, 0, 0, 0, 0, 12, 72], 1):
        diff, top = short_costs(length)
        require(diff == count and top == 2, "small maxima")

    q = k + 2*t + 7
    z = segment(data)*r
    family = [segment(data)*i + segment(s) + segment(data)*(r-i-1)
              for i in range(r) for s in choices if s[1] == "0"]
    require(len(family) == len(set(family)) == 472, "variants")
    f = segment(switch) + segment(data)*(r-1)
    require(f in family, "one-change witness")
    visible = [a + z for a in tag]
    for i, block in enumerate(visible):
        require(reader(block) == i, "visible")
        for silent in family:
            require(reader(tag[i] + silent) == (False, 0, 0), "reset")
            require(reader(block + tag[1-i] + silent + "111") == i, "join")

    # This particular switch works on all tables. A singleton subfamily
    # therefore suffices. Over its two tagged blocks take return word 01.
    e = tag[0] + f + tag[1] + f
    u = e + visible[0] + e + visible[1] + e
    v = e + visible[1] + e + visible[0] + e
    require(len(u) == len(v) == 6224 and u != v, "length")
    require(u.count("1") == v.count("1"), "counts")
    pairs = 0
    for table in tables(2):
        image = set(action("01", table))
        for letter in "01":
            g = action(letter + "01", table)
            require({g[i] for i in image} == image, "common return")
        a, b = action(z, table), action(f, table)
        for i, j in product(range(2), repeat=2):
            require((a[i], a[j]) == (b[i], b[j]), "shared replacement")
            pairs += 1
        if all(len(set(g)) == 2 for g in table.values()):
            require(action("01", table) == action("10", table), "permutation identity")
        require(action(u, table) == action(v, table), "forward")
        require(action(u[::-1], table) == action(v[::-1], table), "two-state reverse")
    require(pairs == 64, "requests")
    for p in (0, 1, 2, 6, 8, 33):
        require(reader(u + "1"*p) == 1 and reader(v + "1"*p) == 0, "last tag")
    # For arbitrary final subsets a directed NFA decision is possible
    # precisely when the accepted reach set has a point outside the other.
    nfa_counts = [0, 0]
    for table in relation_tables(2):
        g, h = action(u, table), action(v, table)
        for i in [1, 2]:
            nfa_counts[0] += bool(g[i] & ~h[i])
            nfa_counts[1] += bool(h[i] & ~g[i])
    require(nfa_counts == [0, 0], "two-state NFA")
    dfa_counts = [0, 0]
    for table in tables(3):
        dfa_counts[0] += action(u, table) != action(v, table)
        dfa_counts[1] += action(u[::-1], table) != action(v[::-1], table)
    require(dfa_counts == [12, 12], "three-state DFA")
    print("Three-state distinguishing DFA tables forward and reverse", dfa_counts)
    print("Two-state NFA tables and starts separating in each order", nfa_counts)
    print("n=2 k=6 t=6 r=59 reader states", q)
    print("All 16 two-state tables, 64 ordered requests and 472 single changes.")
    print("Checked 944 silent resets, 944 joins, both visible tags and six paddings.")
    print("All 256 two-state relation tables with each singleton start checked.")
    print("All 729 three-state deterministic tables checked in both directions.")
    print("All four minima D, R, d and e equal 3 for this example.")
    print("The singleton subfamily works for this example. Return word 01.")
    print("Length", len(u), "zeros", u.count("0"), "ones", u.count("1"))
    print("u SHA-256", sha256(u.encode("ascii")).hexdigest())
    print("v SHA-256", sha256(v.encode("ascii")).hexdigest())


if __name__ == "__main__":
    check()
