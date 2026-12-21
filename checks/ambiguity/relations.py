"""Boolean relations as tuples of bit masks. Check the component lifts."""
from itertools import product


def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t


def ident(n):
    return tuple(1 << x for x in range(n))


def image(s, a):
    z = 0
    for i in bits(s):
        z |= a[i]
    return z


def mul(a, b):
    return tuple(image(s, b) for s in a)


def power(a, k):
    r = ident(len(a))
    while k:
        if k & 1:
            r = mul(r, a)
        k //= 2
        if k:
            a = mul(a, a)
    return r


def table(n, m):
    return tuple((m >> (n*i)) & ((1 << n)-1) for i in range(n))


def transpose(a):
    return tuple(sum(1 << j for j, s in enumerate(a) if s >> i & 1)
                 for i in range(len(a)))


def closure(a):
    for i in range(len(a)):
        v = a[i]
        a = tuple(s | v if s >> i & 1 else s for s in a)
    return a


def sc(a, b):
    v = tuple(r | s | (1 << i) for i, (r, s) in enumerate(zip(a, b)))
    return min(closure(v)) == (1 << len(a)) - 1


def sub(a, b):
    return all(not (x & ~y) for x, y in zip(a, b))


def component_checks(q):
    rels = list(product(range(1 << q), repeat=q))
    # Cache Boolean products via images of each possible input set.
    h = {r: [image(i, r) for i in range(1 << q)] for r in rels}

    def join(u, v):
        row = h[v]
        return tuple(row[s] for s in u)

    def repeat(a, k):
        v = a
        for _ in range(k - 1):
            v = join(v, a)
        return v

    valid = strict = gap = 0
    for x in rels:
        reach = closure(x)
        sx = repeat(x, q)
        cx = join(join(sx, x), sx)
        lc = repeat(cx, q*q)
        right = repeat(x, 2*q*q)
        target = join(join(sx, x), right)
        for y in rels:
            # Every X edge on an X cycle is also in Y.
            if any(not (y[i] >> j & 1) and (i == j or reach[j] >> i & 1)
                   for i in range(q) for j in bits(x[i])):
                continue
            valid += 1
            lhs = join(join(sx, y), right)
            assert sub(target, lhs)
            strict += target != lhs
            dy = join(join(sx, y), sx)
            gap += cx != dy
            rd = repeat(dy, q*q)
            assert join(join(lc, cx), rd) == join(join(lc, dy), rd)
            assert join(join(rd, cx), lc) == join(join(rd, dy), lc)
    print("degree", q, "eligible", valid, "strict inclusions", strict, "distinct blocks", gap)


def ufa(a, b):
    # All unordered pairs that can arise from one start.
    stack = [(i, i) for i in range(len(a))]
    seen = set(stack)
    while stack:
        i, j = stack.pop()
        for d in (a, b):
            if i != j and d[i] & d[j]:
                return False
            for u in bits(d[i]):
                for v in bits(d[j]):
                    z = (u, v) if u < v else (v, u)
                    if z not in seen:
                        seen.add(z)
                        stack.append(z)
    return True


def products(a, b):
    # Check ordinary products too, independently of the pair search.
    todo = [ident(len(a))]
    seen = set(todo)
    while todo:
        r = todo.pop()
        for d in (a, b):
            word = mul(r, d)
            for s, target in zip(r, word):
                assert sum(d[i].bit_count() for i in bits(s)) == target.bit_count()
            if word not in seen:
                seen.add(word)
                todo.append(word)
    return seen


def apply_col(a, r):
    return tuple(sum(r[j] for j in bits(s)) for s in a)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for q in range(1, 4):
        component_checks(q)
