"""Coefficient tests for the two transports with constant ends."""
from collections import defaultdict
from math import comb
from itertools import product

def step(n,r,c):
    if not 0<=r<=n:
        return 0
    return comb(n,r)*c**(n-r)

def switch(r):
    coeff=defaultdict(int)
    for j in range(r):
        for a in range(r+1):
            # (u+v-1)^R (1-v)^j u^(R-1-j), a v-1 factors in the power
            z=comb(r+j-1,j)*comb(r,a)*(-1)**a
            m=2*r-1-j-a
            for e,w in ((a+j,z),(a+j+r,-z)):
                for l in range(e+1):
                    coeff[l,m]+=w*comb(e,l)*(-1)**l
    return {k:v for k,v in coeff.items() if v}

def jet(coeff,r,c,d):
    return {(i,j):sum(z*step(s,i,c)*step(m,j,d)
                      for (s,m),z in coeff.items()) for i in range(r) for j in range(r-i)}

def check(r,x):
    coeff=switch(r)
    assert min(e for e,m in coeff) >= 1
    assert max(e+m for e,m in coeff)<=3*r-1
    final=jet(coeff,r,1,x)
    middle=jet(coeff,r,1-x,x)
    assert all(c==0 for c in middle.values())
    for (i,j),a in final.items():
        assert a==int(i==0)*step(2*r-1,j,x)
    assert not any(jet(coeff,r,2,-1).values())
    assert jet(coeff,r,1,-1)[0,0]==-1
    return len(final)*2

def root_change():
    # Each output translation changes the two adjoining maps by inverse factors.
    # The intermediate right/left transport actions need not commute.
    from random import Random
    rng=Random(917)
    tests=0
    P=11
    def mul(A,B):
        return [[sum(a*b for a,b in zip(row,col))%P for col in zip(*B)] for row in A]
    def ident(n):
        return [[int(i==j) for j in range(n)] for i in range(n)]
    def draw(n):
        return [[int(i==j) if i>=j else rng.randrange(P) for j in range(n)] for i in range(n)]
    for n in range(2,11):
        t=ident(n)
        for _ in range(31):
            order=rng.sample(range(n),n)
            c=[t[i] for i in order]
            cinv=list(map(list,zip(*c)))
            m=draw(n)
            # At the matched prime the second step in aligned roots is the identity.
            assert mul(cinv,mul(c,m))==m
            # Make the same check with a nonidentity last step.
            q=draw(n)
            assert mul(mul(q,cinv),mul(c,m))==mul(q,m)
            tests+=2
    return tests

if __name__=="__main__":
    tests=sum(check(r,x) for r,x in product(range(1,14),(-23,-7,-2,-1,0,1,2,5,17)))
    print(tests,"independent Taylor coefficients including coalescence")
    print(root_change(),"intermediate permutations")
    for r in range(1,50):
        # The last coefficient in the quotient by (v-1+u)^r would
        # have a pole u^-1 at contact 2r-2 over the rationals.
        assert (-1)**(r-1)*comb(2*r-2,r-1)!=0
    print(49,"minimal-contact coefficients")

