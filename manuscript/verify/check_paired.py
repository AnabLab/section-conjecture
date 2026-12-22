"""Exact finite checks for Paired monomials and one scalar output.

Independent-variable Taylor coefficients, including modulo small primes,
nonfree dyadic preimages, jet ranks. Does not test the ATG inputs.
"""
from collections import defaultdict
from itertools import product
from math import comb
from fractions import Fraction
from random import Random


def hermite(n):
    out = defaultdict(int)
    for j in range(n):
        for r in range(j+1):
            out[n+r] += (-1)**r * comb(n+j-1,j)*comb(j,r)
    return [out[j] for j in range(2*n)]


def shift(j,k,c):
    if k > j:
        return 0
    return comb(j,k)*c**(j-k)


def mixed():
    # W and D have independent increments. Test the homogeneous formula
    # at every central W=D, even D=0. Check vanishing on W=0 separately.
    tests = miss = 0
    for n in range(1,14):
        co = hermite(n)
        b = 2*n-1
        for x in (-13,-3,-1,0,1,3,7,23):
            for r in range(n):
                for s in range(n-r):
                    def jet(y,c):
                        return sum(a*shift(i,r,y)*shift(b-i,s,x)
                                   for i,a in enumerate(c))
                    assert jet(0,co)==0
                    goal = int(r==0)*shift(b,s,x)
                    assert jet(x,co)==goal
                    assert sum(a*shift(i,r,1) for i,a in enumerate(co)) == (r==0)
                    miss += (jet(x,co[:-1])!=goal)
                    tests += 1
    assert miss > 0
    print(tests,"mixed Taylor coefficients,",miss,"failures with the last coefficient removed")


def division():
    # Compute division at zero via fractions, independently of the exact product.
    rng = Random(31)
    tests = wrong = 0
    for n,p in product(range(1,8),(3,5,11)):
        b = 2*n-1
        d = [shift(b,j,-p) for j in range(b+1)]
        a = [Fraction(rng.randrange(-91,92),p+1) for _ in range(30)]
        c = [sum(d[j]*a[i-j] for j in range(min(i,b)+1)) for i in range(len(a))]
        def solve(poly):
            q = []
            for i,u in enumerate(poly):
                q.append((u-sum(q[i-j]*d[j] for j in range(1,min(b,i)+1)))/d[0])
            return q
        q = solve(c)
        assert q==a
        assert all(z.denominator%p for z in q)
        tests += len(q)
        bad = [v+(shift(b-1,j,-p)) for j,v in enumerate(c)]
        wrong += sum(z.denominator%p==0 for z in solve(bad))
    assert wrong == tests
    print(tests,"p-integral divisions,",wrong,"nonintegral after lowering contact")


def binrank(rows,p=13):
    piv = {}
    for row in rows:
        x = {j:v%p for j,v in enumerate(row) if v%p}
        while x:
            k = min(x)
            if k not in piv:
                inv = pow(x[k],-1,p)
                piv[k] = {j:v*inv%p for j,v in x.items()}
                break
            t = x[k]
            for j,v in piv[k].items():
                c = (x.get(j,0)-v*t)%p
                if c:
                    x[j] = c
                elif j in x:
                    x.pop(j)
    return len(piv)


def ranks():
    # Use an arbitrary substitution J_i(x) -> J_i(t) fixing constants.
    # The t-only rows and the common constant span the second jet ring.
    rng = Random(8411)
    ntests = 0
    for i,m in product(range(1,8),range(1,14)):
        # m is the dimension of the first jet space in this linear model.
        dim = m+i-1
        X = [[int(r==j) for j in range(dim)] for r in range(dim)]
        N = [list(X[0])] + [[0]*m+[rng.randrange(13) for _ in range(i-1)]
                               for _ in range(m-1)] + X[m:]
        G = [[a-b for a,b in zip(x,n)] for x,n in zip(X,N)]
        assert binrank(X)==dim
        assert binrank([X[0]]+N)==i
        assert binrank(G)==m-1
        ntests += 3
    print(ntests,"jet ranks")


def grade():
    # Store each slot as the actual finite group. A missing slot has
    # the zero subgroup, distinct from the kernel of the presentation.
    # c,h = constant, higher coefficient. K = free kernel variable.
    tests = 0
    for levels in ((0,1),(0,1,2),(0,2,3),(0,1,2,3),(0,2,4)):
        b = levels[-1]
        n = 1<<b
        for wire in ('c','h','I','XN','O','K','ch','cI','XNK'):
            for ratio in (1,2):
                m = n*ratio
                if m**len(wire)>1500:
                    continue
                def T(labels, j=0, cond=False):
                    def good(v):
                        d = dict(zip(wire,v))
                        for name, u in d.items():
                            if labels=='G':
                                if name=='N':
                                    if (u+d['X'])%n:
                                        return False
                                elif name in 'cO' and u%n:
                                    return False
                            elif name not in labels+'K' and u%n:
                                return False
                            if name in 'ch' and u % (1<<levels[j+int(cond and name=='c')]):
                                return False
                        return True
                    return {v for v in product(range(m),repeat=len(wire)) if good(v)}
                js = list(reversed(range(len(levels)-1)))
                seq = [T('G')]+[T('chI',j) for j in js]+[T('cN'),T('XO')]
                goal = [T('chXINO')]+[T('chI',j,True) for j in js]+[T('c'),T('X')]
                s = seq[0]
                for v,w in zip(seq[1:],goal[1:]):
                    assert s & v == w
                    z = {tuple((a+b)%m for a,b in zip(x,y)) for x in s for y in v}
                    assert len(z)*len(w)==len(s)*len(v)
                    s=z
                assert s==goal[0]
                tests += 1
    print(tests,"dyadic subgroup lists with preimages")


if __name__ == "__main__":
    mixed()
    division()
    ranks()
    grade()
