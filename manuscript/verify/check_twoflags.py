"""Finite tests of the flag convolution and the two partial gradings.
Standard Python 3. These test finite identities, not the geometric comparison.
"""
from itertools import product
from math import lcm
from random import Random

def plus(x,y,m):
    return tuple((a+b)%m for a,b in zip(x,y))

def combine(h,k,m):
    return frozenset(plus(x,y,m) for x in h for y in k)

def grade(h,order):
    # Cut by the actual support condition and project to each block.
    n=len(next(iter(h)))
    allow=set()
    parts=[]
    for inds in order:
        allow.update(inds)
        parts.append({tuple(x[j] if j in inds else 0 for j in range(n))
                      for x in h if all(x[j]==0 for j in range(n) if j not in allow)})
    result=frozenset(tuple(map(sum,zip(*p))) for p in product(*parts))
    assert len(result)==len(h)
    return result

def run(wire,levels,extension=1):
    # The scalar model decomposes as a product over wire types.
    # X couples to N and I couples to Q, both with a minus sign.
    a=levels[-1]
    norm=2**a
    m=norm*extension
    n=len(wire)
    def group(free='',link=''):
        def good(v):
            d=dict(zip(wire,v))
            for j,x in d.items():
                if j in link:
                    if (x+d[{'Q':'I','N':'X'}[j]])%norm: return False
                elif j not in free and x%norm: return False
            return True
        return frozenset(v for v in product(range(m),repeat=n) if good(v))
    allvars=group(wire)
    # c = constant, h = other polynomial, K = unconstrained auxiliary.
    W=(group('hXIBK','QN'),group('VBK'),group('VQK'),group('cTNK'),group('XTVOK'))
    def U(j,condition):
        free=group('chIK')
        return frozenset(v for v in free if all(
            x%2**levels[j+int(condition and w=='c')]==0
            for w,x in zip(wire,v) if w in 'ch'))
    def phi(tup):
        p=(0,)*n
        s=[]
        for x in tup:
            p=plus(p,x,m)
            s.append(p)
        return tuple(a for x in s[-1:]+s[:-1] for a in x)
    def embed(u,slots):
        return frozenset(tuple(y for j in range(1,6)
                               for y in (x if j in slots else (0,)*n)) for x in u)
    def indices(groups):
        return [set((i-1)*n+j for i in g for j in range(n)) for g in groups]
    first=indices([[2],[3],[1,4,5]])
    second=indices([[4],[5],[1,2,3]])
    H=frozenset(phi(x) for x in product(*W))
    K=grade(H,first)
    JU=[embed(U(j,False),{1,4,5}) for j in range(len(levels)-1)]
    zero=frozenset({(0,)*(5*n)})
    top=grade(combine(K,JU[0],m),second)
    expected=frozenset(tuple(a for x in xs for a in x) for xs in product(
        allvars,group('BK'),group('VK'),group('cK'),group('XTVK')))
    assert top==expected,(wire,levels,extension,len(top),len(expected))
    for j,h in enumerate(JU):
        raw=combine(K & h,JU[j+1] if j+1<len(JU) else zero,m)
        assert raw==embed(U(j,True),{1,4,5})
        result=grade(raw,second)
        assert result==embed(U(j,True),{1})
        assert result<=top
        top=result
    return len(H)+sum(map(len,JU))

def partition(vals):
    keys={}
    return [keys.setdefault(x,len(keys)) for x in vals]

def pair_test(shape,rng,tries):
    # Check simultaneous coordinates using arbitrary character extensions.
    pts=list(product(*(range(m) for m in shape)))
    whole=frozenset(pts)
    zero=frozenset({(0,)*len(shape)})
    e=lcm(*shape)
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,shape))
    def joinsub(h,k):
        return frozenset(add(v,w) for v in h for w in k)
    def flag():
        f=[zero]
        for j in range(rng.randrange(1,5)):
            u=rng.choice(pts)
            cyclic={tuple(a*i%m for a,m in zip(u,shape)) for i in range(e)}
            f.append(joinsub(f[-1],cyclic))
        return [whole]+f[::-1]
    chars={x:{y:sum(a*b*(e//m) for a,b,m in zip(x,y,shape))%e for y in pts} for x in pts}
    def read(x,S): return tuple(chars[x][y] for y in S)
    steps=0
    for _ in range(tries):
        F,E=flag(),flag()
        a=len(F)-1
        b=len(E)-1
        C={(i,j):F[i]&E[j] for i in range(a+1) for j in range(b+1)}
        coordinates={x:{} for x in pts}
        for i,j in product(range(a),range(b)):
            B=joinsub(C[i+1,j],C[i,j+1])
            q=C[i,j]
            lifts={}
            shuffle=pts[:]
            rng.shuffle(shuffle)
            for x in shuffle:
                y=lifts.setdefault(read(x,B),x)
                coordinates[x][i,j]=tuple((chars[x][z]-chars[y][z])%e for z in q)
            assert len({row[i,j] for row in coordinates.values()})*len(B)==len(q)
        for i,j in product(range(a),range(b)):
            assert partition(read(x,C[i,j]) for x in pts)==partition(
                tuple(uv for (s,t),uv in row.items() if s>=i and t>=j) for row in coordinates.values())
        for l in range(a+b):
            T=zero
            for (i,j),q in C.items():
                if i+j==l:
                    T=joinsub(T,q)
            assert partition(read(x,T) for x in pts)==partition(
                tuple(uv for (s,t),uv in row.items() if s+t>=l) for row in coordinates.values())
            steps+=1
    return steps

def main():
    rng=Random(220012)
    cases=size=0
    for wire in ('c','h','XN','IQ','V','B','T','O','K'):
        for levels in ([0,1],[0,1,2],[0,2],[0,1,2,3],[0,1,3],[0,2,3]):
            for ext in ([1,2] if wire in ('c','h','B') and levels[-1]<3 else [1]):
                size+=run(wire,levels,ext)
                cases+=1
    pairs=[((4,2),90),((4,4),70),((8,2),70),((2,2,2,2),60),((3,3),80)]
    count=sum(pair_test(shape,rng,tries) for shape,tries in pairs)
    print(cases,'five-slot tests,',size,'elements across the input subgroups and diagonal flags')
    print(sum(t for _,t in pairs),'pairs of flags,',count,'convolution thresholds')

if __name__=='__main__': main()
