"""Finite tests for the affine measure estimate in section-power.pdf.

Work with d=2, r=1 or 2 and compute in the group ring, then transform
to (1+Z)^y coordinates.  No leading-term identity is used to construct
the sampled operator outputs.  Python 3 standard library only.
"""
from collections import defaultdict
from math import comb
from random import Random
from functools import lru_cache
from itertools import product

def mul(P, Q, p):
    out=defaultdict(int)
    for (a,b),x in P.items():
        for (c,d),y in Q.items():
            out[a+c,b+d]+=x*y
    return {k:v%p for k,v in out.items() if v%p}

def invariants(p):
    # coefficients of the polynomial in Section 6
    co=[{(0,0):1}]
    for a,b in product(range(p),repeat=2):
        co=co+[{}]
        for i in reversed(range(1,len(co))):
            A=mul(co[i-1],{(1,0):a,(0,1):b},p)
            for k,v in A.items():
                co[i][k]=(co[i].get(k,0)+v)%p
                if not co[i][k]:
                    del co[i][k]
    return [(d,c) for d,c in enumerate(co) if d and c]

def valid_matrix(p,random):
    while True:
        a,b,c,d=(random.randrange(2*p) for _ in range(4))
        if (a*d-b*c)%p:
            return a,b,c,d

@lru_cache(None)
def binomial(n,p):
    return {j:comb(n,j)%p for j in range(n+1) if comb(n,j)%p}

def group_basis(P,p):
    out=defaultdict(int)
    for (a,b),z in P.items():
        for i,x in binomial(a,p).items():
            for j,y in binomial(b,p).items():
                out[i,j]+=(-1)**(a+b-i-j)*z*x*y
    return {k:v%p for k,v in out.items() if v%p}

def act(P,data,p,n,r,cut):
    out=defaultdict(int)
    for (i,j),c in group_basis(P,p).items():
        for w,x,y,(a,b,e,d) in data:
            out[(x+a*i+b*j)%(p**n),(y+e*i+d*j)%(p**(n-1)) if r==2 else 0]+=w*c
    result=defaultdict(int)
    for (a,b),z in out.items():
        if z%p:
            for i,x in binomial(a,p).items():
                if i<=cut:
                    for j,y in binomial(b,p).items():
                        if i+j<=cut:
                            result[i,j]+=z*x*y
    return {k:v%p for k,v in result.items() if v%p}

def check(p,n,t,r,random):
    (da,A),(db,B)=invariants(p)
    assert (da,db)==(p**2-p,p**2-1)
    # D(delta_0)=(1+Z_1)^7(1+Z_2)^2 Z_1^t, and linear parts vary.
    data=[((-1)**(t-i)*comb(t,i),7+i,2,valid_matrix(p,random)) for i in range(t+1)]
    q=1
    while q<=t:
        q*=p
    count=0
    P={(0,0):1}
    for i in range(6):
        Q=P
        for j in range(6 if r==2 else 1):
            cut=t+q*(i*da+j*db)
            if cut>=p**(n-1):
                break
            Qq={(q*a,q*b):z for (a,b),z in Q.items()}
            expect={(a+t,b):z for (a,b),z in Qq.items() if r==2 or b==0}
            assert expect and act(Qq,data,p,n,r,cut)==expect,(p,n,t,r,i,j)
            count+=1
            Q=mul(Q,B,p)
        P=mul(P,A,p)
    return count

if __name__=="__main__":
    random=Random(546654)
    count=sum(check(p,n,t,r,random) for p,n in ((2,6),(3,5),(5,4)) for t in (0,1,2,3,4) for r in (1,2))
    print("Checked",count,"invariant products by direct permutation and group ring calculations.")
