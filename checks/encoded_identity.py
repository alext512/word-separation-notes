"""Evaluate a sample Hall identity before and after the binary encoding."""
from itertools import product, permutations
from math import lcm
import sys


def check(n):
    k = lcm(*range(1,n+1))
    # Hall powers contain the identity. Alternating these reflexive powers
    # for n-1 rounds in either order gives the closure of their union.
    left = ("0"*k+"1"*k)*max(1,n-1)
    right = ("1"*k+"0"*k)*max(1,n-1)
    w, a, b = "0", "0", "10"
    for _ in range(n):
        w, a, b = w+a+b, a+b, a+a+b
    def encode(v):
        return w+"".join((a+b,b+a)[int(x)] for x in v)
    u,v = encode(left),encode(right)
    assert u!=v and sorted(u)==sorted(v)
    # Represent a relation by an integer with n bits per row.
    mask = (1<<n)-1
    rel = range(1<<(n*n))
    unit = sum(1<<(i*n+i) for i in range(n))
    perms = [sum(1<<(i*n+p[i]) for i in range(n)) for p in permutations(range(n))]
    hall = [any(t&p == p for p in perms) for t in rel]
    def image(x,t):
        out = 0
        for i in range(n):
            if x>>i&1:
                out |= mask & (t>>(n*i))
        return out
    img = [[image(x,t) for x in range(mask+1)] for t in rel]
    mul = [[sum(img[t][(s>>(n*i))&mask]<<(n*i) for i in range(n))
            for t in rel] for s in rel]
    def evaluate(bits,x,y):
        h = unit
        for bit in bits:
            h = mul[h][x if bit=="0" else y]
        return h
    hcount = failed = 0
    for x,y in product(rel,repeat=2):
        test = evaluate(left,x,y)==evaluate(right,x,y)
        if hall[x] and hall[y]:
            assert test
            hcount += 1
        failed += int(not test)
        # Direct word-by-word evaluation without cut information.
        assert evaluate(u,x,y)==evaluate(v,x,y)
    assert n==1 or failed>0
    print(n, len(left), len(u), hcount, failed, len(rel)**2)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(sys.version.split()[0])
    print("n, input length, encoded length, Hall pairs, raw failures, encoded equalities")
    for n in (1,2,3):
        check(n)
