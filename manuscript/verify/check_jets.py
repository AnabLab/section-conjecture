"""Exact tests of the rank count in the two-output table (Section 17).

A polynomial toy model of the graph identity is tested over a finite field.
This checks the linear-algebra deductions only. The relative-period and
adelic comparison assertions in the paper are not tested by this program.
"""
from itertools import combinations_with_replacement
from math import comb
from functools import reduce
from operator import mul

prime = 101
width = 6
zero = (0,)*width
R = 3

class Jet:
    def __init__(self,terms):
        if isinstance(terms,Jet):
            self.c=terms.c
            return
        if isinstance(terms,int):
            terms={zero:terms}
        self.c = {k:v%prime for k,v in terms.items() if v%prime and sum(k)<R}

    def __add__(self,other):
        d=self.c.copy()
        for k,v in Jet(other).c.items():
            d[k]=d.get(k,0)+v
        return Jet(d)
    __radd__=__add__
    def __neg__(self):
        return Jet({k:-v for k,v in self.c.items()})
    def __sub__(self,other):
        return self + -Jet(other)
    def __rsub__(self,other):
        return Jet(other) + -self
    def __mul__(self,other):
        d={}
        for k,v in self.c.items():
            for l,w in Jet(other).c.items():
                term=tuple(a+b for a,b in zip(k,l))
                if sum(term)<R:
                    d[term]=d.get(term,0)+v*w
        return Jet(d)
    __rmul__=__mul__
    def __pow__(self,n):
        return reduce(mul,[self]*n,Jet(1))

def coords(*centers):
    return [Jet({tuple(int(i==j) for i in range(width)):1})+a
            for j,a in enumerate(centers)]

def monomials(series,bound):
    return [reduce(mul,m,Jet(1)) for j in range(bound)
            for m in combinations_with_replacement(series,j)]

def rank(rows,i):
    lead={}
    for vector in rows:
        row={(j,k):v for j,f in enumerate(vector) for k,v in Jet(f).c.items() if sum(k)<i}
        while row:
            a=max(row)
            if a not in lead:
                inv=pow(row[a],-1,prime)
                lead[a]={u:v*inv%prime for u,v in row.items()}
                break
            b=row[a]
            for u,v in lead[a].items():
                row[u]=(row.get(u,0)-b*v)%prime
                if row[u]==0:
                    del row[u]
    return len(lead)

def top(terms):
    return [(f,0) for f in terms]

def test(t0,theta,d,arc):
    # X=(x,y,z), s=x+delta.  Along the arc,
    # x=t, y=t^2+(t-theta)^R t, z=t y.
    # The two polynomials L vanish on the arc.  At the common point
    # the equations f1=y-x^2 and f2=z-xy vanish, with independent jets.
    u0=t0 if arc else 3
    b0=u0*u0+((u0-theta)**R*u0 if arc else 0)
    x,y,z,delta,s,t=coords(u0,b0,u0*b0,11,u0+11,t0 if arc else theta)
    X=[x,y,z]
    m=(t-theta)**R
    arcY=t*t+m*t
    A=monomials(X,R)
    At=monomials([t,arcY,t*arcY],R)
    J=top([(s-x-delta)*f for f in monomials([x,y,z,delta,s],R)])
    I=top([(y-x*x)*f for f in A]+[(z-x*y)*f for f in A])
    Q=[(0,t*f) for f in At]+[(0,0) for f in At]
    # H-multiples reduce arbitrary powers of the auxiliary variable.
    L1=y-(s-delta)**2-(s-delta-theta)**R*(s-delta)
    L2=z-y*(s-delta)
    P=top(monomials([L1,L2],d+1))
    T=top([t**j for j in range(R)])
    B=[(m*t**j,-(t**j)) for j in range(R)]
    V=[(0,t**j) for j in range(R)]
    # Multiplication by a common invertible germ leaves all ranks unchanged.
    unit=t+2*delta+5
    assert unit.c[zero]
    def charged(rows,i):
        return rank(J+rows,i)-rank(J,i)
    checks=0
    for i in range(1,R+1):
        h=comb(5+i-1,5)-comb(4+i-1,4)
        assert rank(J,i)==h
        n=comb(3+i-1,3)
        if arc:
            G=P[1:]+top([a-b for a,b in zip(A,At)])
            G += [(f,-v) for (f,_),(_,v) in zip(I,Q)]+B
            for rows,cost in [(G,n+i-1),(V+Q,i),(P[:1]+T+top(At),i)]:
                assert charged(rows,i)<=cost
                assert rank([(unit*f,unit*g) for f,g in J+rows],i)==rank(J+rows,i)
                checks+=1
        else:
            assert charged(P+I,i)<=n
            for rows,cost in [(I,n-i),(B+V,i),(V,i),(B,i),
                              (P[:1],1),(top(A)+T+V,n+2*i-1)]:
                assert charged(rows,i)==cost
            checks+=7
    return checks

if __name__=="__main__":
    for R in range(2,6):
        print("order",R,"checked entries",sum(test(t,theta,d,arc)
              for t,theta in ((7,8),(4,9)) for d in (1,R-1) for arc in (False,True)))
