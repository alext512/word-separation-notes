"""Partial reflections, all shortest orders and the record-time comparison."""
from itertools import product
from math import isqrt
import sys


def compose(f, g):
    return tuple(g[x] if x is not None else None for x in f)


def maps(n):
    return (tuple((-x-1)%n for x in range(n)),
            tuple((-x)%n if x else None for x in range(n)))


def width(w):
    s = low = high = 0
    for j,c in enumerate(w):
        if c == "1":
            s += -1 if j%2 else 1
            low,high = min(low,s),max(high,s)
    return high-low


def size(f):
    y = [s for s in f if s is not None]
    assert len(y)==len(set(y))   # A partial matching, one rectangle per edge.
    return len(y)


def raw(n):
    z,o = maps(n)
    idn = tuple(range(n))
    t = idn
    for k in range(n):
        t = compose(t,compose(z,o))
        assert size(t)==n-k-1
    count = 0
    for k in range(11):
        for letters in product("01",repeat=k):
            f = idn
            for c in letters:
                f = compose(f,(z,o)[int(c)])
            assert size(f) == max(n-width(letters),0)
            count += 1
    return count


def tree(n,depth):
    z,o = maps(n)
    def visit(w,a,b,i):
        assert size(w)==max(n-i,0)
        if i==depth:
            return 1
        total = 1
        for c in (compose(a,b),compose(b,a)):
            total += visit(compose(w,c), c, compose(a,c), i+1)
        return total
    return visit(z,z,compose(o,z),0)


def scan(w):
    out = []
    for k in range(1,len(w)+1):
        a = w[-k:]
        if (w+a).find(w,1)==k:
            out.append(a)
            if len(out)==2:
                return out
    raise AssertionError("two short returns expected after the first level")


def record_steps(count):
    s = lo = hi = 0
    records = [0]
    for j in range(1,count+1):
        s += 1-2*(isqrt(2*j*j)%2)
        if s<lo or s>hi:
            records.append(j)
            lo,hi = min(lo,s),max(hi,s)
    return records


def histories(depth):
    records = record_steps(20000)
    for i in range(2,len(records)):
        assert records[i]==2*records[i-1]+records[i-2]+1
    print("records through 20000", records)
    pos = [2*j+isqrt(2*j*j)-1 for j in range(1,records[depth]*8+1)]
    bits = ["0"]*(1+pos[-1])
    for j in pos:
        bits[j] = "1"
    stream = "".join(bits)
    assert width(stream[:pos[records[depth]-1]+1])==depth
    nodes = [("0","0","10")]
    for i in range(1,depth+1):
        children = []
        for w,a,b in nodes:
            for c in [a+b,b+a]:
                W = w+c
                assert scan(W) == [c,a+c]
                assert W.count("1")==records[i] and width(W)==i
                assert W in stream
                children.append((W,c,a+c))
        nodes = children
        assert stream.startswith(nodes[0][0])
        print("level, orders, |w|, ones", i,len(nodes),len(nodes[0][0]),records[i])
    # Each phase interval gives one value at a discontinuity. Check bounded
    # displacement from the integer-square-root walk at several levels.
    S = [0]
    for j in range(1,records[depth]+1):
        S.append(S[-1]+1-2*(isqrt(2*j*j)%2))
    pairs = 0
    for i in range(1,depth+1):
        for k in range(1,records[i]+1):
            for h in range(1,k+1):
                assert abs(1+S[k-h]-S[h-1]) <= i
                pairs += 1
    print("phase cases", pairs)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(sys.version.split()[0])
    histories(7)
    print("direct arbitrary (word,n) through length 10",sum(raw(n) for n in range(1,13)))
    print("composed (history,n) through level 13",sum(tree(n,13) for n in range(1,16)))
