"""Finite checks for the growing etale quotient. Uses only the standard library."""
from collections import Counter
from itertools import product
from math import comb
from random import Random

def determinant(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in M[1:]])
               for i, x in enumerate(M[0]))

def vp(x, p):
    assert x
    t = 0
    while x % p == 0:
        x //= p
        t += 1
    return t

def test_orbits():
    checked = 0
    for p, H in [(3, [[1]]), (3, [[3]]), (5, [[2]]), (3, [[0,2],[1,0]]),
                 (3, [[1,0],[0,3]]), (3, [[1,1,0],[0,2,1],[1,0,1]])]:
        f = len(H)
        e = vp(determinant(H), p) + f
        for a in [tuple([0]*f), tuple([p]*f), tuple(range(1, f+1))]:
            for m in range(1, max(3, 9//f)+1):
                if p**(f*m) > 100000:
                    continue
                R = p**m
                def F(x):
                    return tuple((x[i]+a[i]+p*sum(u*v for u,v in zip(x, row)))%R
                                 for i,row in enumerate(H))
                seen, orbits = set(), Counter()
                for x in product(range(R), repeat=f):
                    if x in seen:
                        continue
                    z, length = x, 0
                    while z not in seen:
                        seen.add(z)
                        z = F(z)
                        length += 1
                    assert z == x and R % length == 0
                    orbits[length] += 1
                for j in range(m+1):
                    points = sum(i*n for i,n in orbits.items() if i <= p**j)
                    assert points <= p**(f*j+e)
                assert sum(orbits.values()) <= p**e*(m+1)*p**((f-1)*m)
                checked += 1
    return checked

# The two-variable leading term check is over F_3[Y,Z].
p = 3
one = {(0,0):1}
def add(*terms):
    c = Counter()
    for d, k in terms:
        for a, x in d.items():
            c[a] += k*x
    return {i:x%p for i,x in c.items() if x%p}
def mul(F, G, trunc=(10000,10000)):
    R = Counter()
    for (i,j), a in F.items():
        for (k,l), b in G.items():
            if i+k < trunc[0] and j+l < trunc[1]:
                R[i+k,j+l] += a*b
    return {i:x%p for i,x in R.items() if x%p}
def frob(F,q):
    return {(q*i,q*j):a for (i,j),a in F.items()}
def delta(x):
    return {(i,j):a%p for i in range(x[0]+1) for j in range(x[1]+1)
            if (a:=comb(x[0],i)*comb(x[1],j))%p}
def substitute(F,U,V):
    R = {}
    for (i,j), c in F.items():
        m = one
        for _ in range(i):
            m = mul(m,U)
        for _ in range(j):
            m = mul(m,V)
        R = add((R,1),(m,c))
    return R
def apply(h,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in h)
def translate(a,b):
    return tuple(u+v for u,v in zip(a,b))
def lin(x):
    return add(({(1,0):1},x[0]),({(0,1):1},x[1]))
def deformed(x):
    return add((delta(x),1),(one,-1))
def cols(h):
    return tuple(zip(*h))
def pc(F,d):
    return {k:x for k,x in F.items() if sum(k)==d}

def test_columns():
    GL = [((a,b),(c,d)) for a,b,c,d in product(range(3), repeat=4)
          if (a*d-b*c)%p]
    D = {(0,6):1,(2,4):1,(4,2):1,(6,0):1}
    E = {(6,2):1,(4,4):1,(2,6):1}
    for h in GL:
        for Q in [D,E]:
            assert substitute(Q, *map(lin,cols(h))) == Q
    Qs = [one, D, E, mul(D,D), mul(D,E)]
    actions = {(h,k):substitute(Q,*map(deformed,cols(h)))
               for h in GL for k,Q in enumerate(Qs)}
    rng = Random(151)
    tests, live = 0, 0
    order = Counter()
    for it in range(82):
        x = (rng.randrange(3),rng.randrange(2))
        v = rng.choice([(0,1),(1,0),(1,1)])
        measure = [((rng.randrange(4), rng.randrange(4)),rng.choice(GL),rng.choice([1,2]))
                   for _ in range(3)]
        if it % 4 == 0:
            s = 1+(it//4)%4
            h = rng.choice(GL)
            v = (int(h[1][0]!=0),int(h[1][0]==0))
            measure = [((i,0),h,(-1)**(s-i)*comb(s,i)) for i in range(s+1)]
        terms = [(h,apply(h,v)[1]%p,delta(translate(a,apply(h,x))),u)
                 for a,h,u in measure]
        C = add(*[(F,alpha*u) for h,alpha,F,u in terms])
        if not C:
            continue
        s = min(map(sum,C))
        P = pc(C,s)
        order[s] += 1
        power = 1
        while power <= s:
            power *= p
        for b,n in [(1,3),(2,4),(3,4),(3,5)]:
            trunc = ((p-1)*p**(b-1),p**n)
            if trunc[0] <= 2*s+1:
                continue
            q = p**(n-1)
            for k,Q in enumerate(Qs):
                # Full action on the truncated ring, without replacing any
                # deformed linear terms by their initial homogeneous forms.
                R = {}
                for h,alpha,F,u in terms:
                    T = frob(deformed(apply(h,v)),q)
                    w = mul(T, F, trunc)
                    R = add((R,1),(mul(w,frob(actions[h,k],power),trunc),u))
                r = sum(next(iter(Q)))
                first = q + s + power*r
                assert all(sum(a)>=first for a in R)
                expected = mul(mul({(0,q):1},P,trunc),frob(Q,power),trunc)
                assert pc(R,first)==expected
                live += int(bool(expected))
                tests += 1
    assert max(order)>=4 and live>0
    return tests, live, dict(order)

if __name__=="__main__":
    print("Affine Frobenius actions checked",test_orbits())
    print("Truncated actions, nonzero initial products and witness orders",test_columns())

def test_projector():
    """Check the cyclic reassembly in the integral group ring on each coefficient."""
    seen=0
    for p,c,f,b in [(3,2,1,1),(3,2,2,2),(3,3,1,2),(3,3,2,2),
                    (5,2,1,2),(5,2,2,2),(7,3,1,1),(7,3,2,1)]:
        m=p**b
        vectors=list(product(range(m), repeat=c))
        reps=[w for w in vectors if next((x for x in w[:f] if x%p),0)==1]
        assert len(reps)*((p-1)*m//p)==m**c-(m//p)**f*m**(c-f)
        for x in vectors:
            v=0
            for w in reps:
                dot=sum(a*b for a,b in zip(x,w))%m
                if dot % (m//p)==0:
                    v+=p*(dot==0)-1
            in_w=not any(x[f:]) and all(u%(m//p)==0 for u in x[:f])
            assert v*p**f==m**(c-1)*p*(p**f*(not any(x))-in_w)
            seen+=1
    return seen

if __name__=="__main__":
    print("Cyclic norm coefficients checked",test_projector())

