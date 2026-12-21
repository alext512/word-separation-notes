"""Editorial readback of the common endpoint correction and reported cut counts.
Local checks of formulas (10) and (15), the count and the two-generator reduction.
"""
from math import comb

def move(q,x,bit,exchanged):
    if bit == exchanged:
        return {(x+1)%q}
    special={0:{6},6:{0},1:{7},7:{1},8:{9},9:{10},10:{8},
             2:set(),4:{2,4},3:{3},5:{3}}
    return special.get(x,{x})

def after_runs(q,runs,exchanged):
    states={11}
    seen=[]
    for bit,n in runs:
        for _ in range(n):
            states=set().union(*(move(q,x,bit,exchanged) for x in states))
        assert len(states)==1
        seen.append(next(iter(states)))
    return seen

def padding():
    total=0
    for q in range(17,257):
        P=((0,q),)
        T=((0,q-3),(1,1),(0,2),(1,q-1))
        assert sum(t for _,t in T)==2*q-1
        for switch,expected in [(False,[8,9,11,11]),(True,[11,12,12,11])]:
            assert after_runs(q,P,switch)==[11]
            assert after_runs(q,T,switch)==expected
        first=(q-1)*(2*q-2)
        for s in range(first,first+q):
            j=(-s)%q
            rem=s-j*(2*q-1)
            assert rem>=0 and rem%q==0
            assert rem//q*q+j*(2*q-1)==s
            total+=1
        s=first-1
        assert s-((-s)%q)*(2*q-1)<0
    print('q=17..256. Both singleton trajectories and first admissible representative of each residue passed.',total,'residue checks.')

def counts():
    # Keep the matched proper prefix. Each labeled circular avoider has exactly one initial state.
    pat='101010'
    def advance(i,b):
        tail=pat[:i]+str(b)
        return max(j for j in range(7) if tail.endswith(pat[:j]))
    edges=[[advance(i,b) for b in (0,1)] for i in range(6)]
    assert edges==[[0,1],[2,1],[0,3],[4,1],[0,5],[6,1]]
    # Group by initial state, current state and weight to count circular and linear exclusions exactly.
    walks={(i,i,0):1 for i in range(6)}
    expected={55:67152930436486,56:586240693815372,57:2064970744556578,
              58:5892446161414222,59:15265519515777376,60:5261116340724856}
    for q in range(1,61):
        nxt={}
        for (start,i,w),mult in walks.items():
            for bit,j in enumerate(edges[i]):
                if j==6:continue
                key=(start,j,w+bit)
                nxt[key]=nxt.get(key,0)+mult
        walks=nxt
        if q<17:continue
        middle=sum(comb(q,j) for j in range(6,q-5))
        circular=sum(v for (i,j,w),v in walks.items() if i==j)
        cuts=middle-sum(v for (i,j,w),v in walks.items() if i==j and 6<=w<=q-6)
        assert (cuts>2**(q-1))==(q>=55)
        if q<55:assert circular>=2**(q-1)
        if q in (54,55):assert cuts=={54:8926351340300642,55:18081551447484074}[q]
        if q>=55:
            excluded=circular if q<60 else sum(v for (i,j,w),v in walks.items() if i==0)
            assert middle-excluded-2**(q-1)==expected[q]
        if q==60:
            linear=middle-sum(v for (i,j,w),v in walks.items() if i==0 and 6<=w<=q-6)
            assert linear==581721868655960898>2**(q-1)
        if q in (54,55,60):print('q',q,'designated circular cuts',cuts,'half',2**(q-1))
    print('Verified six margins, using the linear certificate at 60. Longer lengths follow by extending good prefixes.')
    print('Scope: the cut test certifies the exact-budget step. It gives no numerical length threshold.')


def geometric_masks():
    """Find a short finite example by direct enumeration, then test every affine pair."""
    from itertools import product
    primes=(2,3,5)
    symbols=[(p,c) for p in primes for c in range(1,p)]
    def signature(bits):
        return tuple(sum(e*pow(c,h,p) for h,e in enumerate(reversed(bits)))%p for p,c in symbols)
    def collision():
        for length in range(1,17):
            seen={}
            for bits in product(range(2),repeat=length):
                sig=signature(bits)
                if sig in seen:
                    return seen[sig],bits
                seen[sig]=bits
        raise AssertionError('no short example')
    first,second=collision()
    assert first!=second and len(first)==len(second) and signature(first)==signature(second)
    # Exercise cancellation separately even if the earliest collision has no common suffix.
    first+=(0,1,1)
    second+=(0,1,1)
    removed=0
    while first[-1]==second[-1]:
        assert signature(first)==signature(second)
        first,second=first[:-1],second[:-1]
        removed+=1
    assert removed==3 and signature(first)==signature(second)
    expanded=[tuple(bit for e in mask for bit in (e,1-e)) for mask in (first,second)]
    assert sum(expanded[0])==sum(expanded[1]) and expanded[0][-1]!=expanded[1][-1]
    total=0
    for p in primes:
        updates=list(product(range(1,p),range(p)))
        for maps in product(updates,repeat=2):
            for start in range(p):
                def act(word):
                    x=start
                    for bit in word:
                        a,b=maps[bit]
                        x=(a*x+b)%p
                    return x
                assert act(expanded[0])==act(expanded[1])
                total+=1
    print('Masks', ''.join(map(str,first)), ''.join(map(str,second)),
          'agree for nonzero slopes mod 2,3,5. Removed',removed,'common bits.')
    print('Affine pair and initial value checks',total)

def layers():
    """Realize the formal X,Y assignment with a small number of active layers and fixed points."""
    from itertools import permutations,product
    def times(f,g):
        return tuple(g[y] for y in f)
    def inverse(f):
        ans=[None]*len(f)
        for i,j in enumerate(f):
            ans[j]=i
        return tuple(ans)
    def power(f,j):
        ans=tuple(range(len(f)))
        for _ in range(j):
            ans=times(ans,f)
        return ans
    tables=letters=products=0
    for k in (2,3):
        perms=list(permutations(range(k)))
        for a in (2,3):
            degree=k*a+2
            X=tuple((s+k)%(k*a) if s<k*a else s for s in range(degree))
            for assignment in product(perms,repeat=a):
                tables+=1
                Y=tuple(i*k+assignment[i][s] for i in range(a) for s in range(k))+tuple(range(k*a,degree))
                codes=[times(times(power(X,j),Y),power(X,a-j)) for j in range(a)]
                for j,word in enumerate(codes):
                    assert word[:k]==assignment[j]
                    assert all(i//k==w//k for i,w in enumerate(word))
                    assert all(word[x]==x for x in range(a*k,degree))
                    letters+=1
                def conjugate(us,vs,h):
                    uh=power(us,h)
                    return times(times(uh,times(vs,inverse(us))),inverse(uh))
                for j in range(1,a):
                    for h in range(6):
                        f=conjugate(codes[0],codes[j],h)
                        g=conjugate(assignment[0],assignment[j],h)
                        assert f[:k]==g
                        products+=1
    print('Layer assignments',tables,'codes',letters,'conjugates',products,'with two fixed padding points.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    padding()
    counts()
    geometric_masks()
    layers()
