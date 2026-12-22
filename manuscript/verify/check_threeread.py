"""Finite models for the varying-time estimate in Three comparisons.

Use the convolution coordinates of two arbitrarily filtered finite abelian
2-groups to evaluate their pairwise readings. The common central term may
be arbitrary. Check the exact inequality before absorbing both small cold
terms, including for nonsplit filtrations in the raw scalar coefficients.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(22391)
def length(H):
    assert len(H)>0 and not len(H)&(len(H)-1)
    return len(H).bit_length()-1

def dot(J,K):
    return sum(length(D & E) for D in J for E in K)
def b(J,K,u):
    return dot(J,K)-F(dot(J,J),2*u)
def check(a, cuts, wire):
    n=2**a
    shape=[n*(2 if name=='m' else 1) for name in wire]
    A=set(product(*(range(r) for r in shape)))
    slots=[i for i,s in enumerate(wire) if s not in 'mhk']
    B={tuple(x[i] for i in slots) for x in A}
    M={tuple(u for i,u in enumerate(x) if i not in slots) for x in A}
    assert len(A)==len(B)*len(M)
    def subgroup(ambient,idx,names,g=False,j=0,zero=False):
        sub=set()
        for x in ambient:
            y=dict(zip(idx,x))
            if 'd' in y:
                if (y.pop('d')-y.get('m',0))%n: continue
            if any(u for c,u in y.items() if c not in names): continue
            if g and (y.get('N',0)+y.get('X',0))%n: continue
            if any(y.get(c,0)%(2**cuts[j]) for c in 'mh'): continue
            if (zero or g) and y.get('m',0)%(2**(a if g else cuts[j+1])): continue
            sub.add(x)
        return sub
    def s(names,**kwargs):
        return subgroup(A,wire,names+'k',**kwargs)
    def h(names):
        return subgroup(B,[wire[i] for i in slots],names)
    G=[s('mhIXN',g=True)]
    CN=[h('CN')]
    K=[h('CXO')]
    U0=s('mhIC')
    FA=[U0,U0]+[s('mhI',j=j) for j in range(1,len(cuts)-1)]
    VA=[s(wire),U0]+[s('mhI',j=j,zero=True) for j in range(len(cuts)-1)]
    VB=[h('CX'),h('C')]
    for flag in (G,CN,K,FA,VA,VB):
        assert all(X>=Y for X,Y in zip(flag,flag[1:]))
    def random_flag(X):
        flag=[X]
        for _ in range(5):
            w=[rng.randint(0,n-1) for _ in range(len(next(iter(X))))]
            d=2**rng.randint(1,a)
            X={x for x in X if sum(r*u for r,u in zip(w,x))%d==0}
            flag.append(X)
        return flag
    for _ in range(23):
        Bz=random_flag(B)
        Mz=random_flag(M)
        Az=[]
        for X,Y in zip(Bz,Mz):
            Az.append({p for p in A if tuple(p[i] for i in slots) in X
                   and tuple(v for i,v in enumerate(p) if i not in slots) in Y})
        da,db=dot(Az,Az),dot(Bz,Bz)
        gap=(dot(Az,VA)+dot(Bz,VB)-dot(Az,G)-dot(Bz,CN)
                -dot(Az,FA)-dot(Bz,K))
        assert gap>=0
        for t in (1,3,7,23,91):
            U=t**3
            v=F(1,F(1,t)+F(6,U))
            alpha=F(rng.randint(-11,19),5)
            assert alpha/t+6*alpha/U==alpha/v
            lhs=b(Az,G,t)+b(Az,FA,U)-b(Az,VA,v)
            # the sum of b on the two opposite directions on B equals -db/U
            rhs=b(Bz,VB,v)-b(Bz,CN,t)-b(Bz,K,U)+F(2*db,U)
            assert rhs-lhs+F(5*da+db,2*U)==gap
            yield gap

gaps=[]
for a,cuts,wire in ((1,[0,1],"mhkIXNCO"),(2,[0,1,2],"mXNCO"),
                 (2,[0,2],"mhXNI"),(3,[0,1,2,3],"mCNX"),
                 (2,[0,1,2],"hIXNCO"),(3,[0,2,3],"mIC"),
                 (2,[0,1,2],"mCIO"),(1,[0,1],"mhkXNCIOd")):
    # d models a matched copy of m modulo n in the scalar factor.
    gaps+=list(check(a,cuts,wire))
assert any(gaps) and not all(gaps)
print(len(gaps),'exact decoupling identities,',sum(g>0 for g in gaps),'strict')

