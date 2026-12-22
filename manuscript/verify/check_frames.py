"""Finite matrix checks accompanying section-atlas.pdf, Sections 20.5 and 21.6.

All arithmetic is exact. These tests are confined to the identities on finite
labels and truncated transport matrices. They do not test the limiting estimates.
"""
from itertools import product
from math import comb
from random import Random

rng = Random(315131)
p = 101

def mat(rows, cols, entry):
    return [[entry(i,j)%p for j in range(cols)] for i in range(rows)]

def ident(n):
    return mat(n,n,lambda i,j:i==j)

def multiply(a,b):
    assert len(a[0])==len(b)
    return [[sum(x*y for x,y in zip(row,c))%p for c in zip(*b)] for row in a]

def compose(*matrices):
    a=matrices[0]
    for b in matrices[1:]:
        a=multiply(a,b)
    return a

def transpose(a):
    return list(map(list,zip(*a)))

def block(a,b,c,d):
    return [x+y for x,y in zip(a,b)]+[x+y for x,y in zip(c,d)]

def extend(a,n):
    return mat(n*len(a),n*len(a[0]),lambda i,j:a[i%len(a)][j%len(a[0])] if i//len(a)==j//len(a[0]) else 0)

def permutation(n):
    idx=rng.sample(range(n),n)
    return mat(n,n,lambda i,j:idx[j]==i)

def randmat(a,b):
    return mat(a,b,lambda i,j:rng.randrange(p))

def negate(a):
    return [[-x%p for x in row] for row in a]

def shear(x,low):
    n=len(x)
    i,z=ident(n),mat(n,n,lambda a,b:0)
    return block(i,z,x,i) if low else block(i,x,z,i)

def double(a,b):
    n=len(a)
    i,z=ident(n),mat(n,n,lambda a,b:0)
    return compose(shear(a,False),shear(negate(b),True),shear(a,False),block(z,negate(i),i,z))

def change(n,rows,cols,orientation):
    # translate powers z^j to (z-1)^i or back, then truncate
    return mat(rows*n,cols*n,lambda i,j:(comb(j//n,i//n)*orientation**(j//n-i//n)
        if i%n==j%n and i//n<=j//n else 0))

def convolution(series,D):
    a,b=len(series[0]),len(series[0][0])
    return mat(a*D,b*D,lambda i,j:series[i//a-j//b][i%a][j%b] if i//a>=j//b else 0)

def step(F,H,n,D):
    # H=F' at 0 and F at 1. Covariance holds even for arbitrary Taylor data.
    m=len(H[0])
    return compose(change(n,D,2*D,-1),convolution(F,2*D),
                   change(m,2*D,D,1),convolution(H,D))

def path(frames,n,D):
    a,b=ident(n*D),ident(n*D)
    for g,h in zip(frames,frames[1:]):
        F=[randmat(n,n+1) for _ in range(2*D)]
        H=[randmat(n+1,n) for _ in range(D)]
        T=step(F,H,n,D)
        Tnew=step([multiply(h,i) for i in F],[multiply(i,transpose(g)) for i in H],n,D)
        assert Tnew==compose(extend(h,D),T,transpose(extend(g,D)))
        S=extend(permutation(n),D)
        Snew=compose(extend(h,D),S,transpose(extend(h,D)))
        a,b=compose(S,T,a),compose(Snew,Tnew,b)
    C=extend(frames[0],D)
    assert b==compose(C,a,transpose(C))
    return a,b

def check_frame(n,D):
    charts=[permutation(n) for _ in range(4)]
    charts.append(charts[0])
    A,Anew=path(charts,n,D)
    B,Bnew=path(charts[::-1],n,D)
    C=extend(charts[0],2*D)
    assert double(Anew,Bnew)==compose(C,double(A,B),transpose(C))

def check_quotient(b,s):
    # X=(Z/2^b)^2, Q=(Z/2^s)^2.  Sections use a pair of arbitrary lifts.
    N,M=2**b,2**s
    def coordinate(A,x,mod):
        return tuple(sum(ai*xi for ai,xi in zip(row,x))%mod for row in A)
    def section(x,L):
        q=tuple(v%M for v in x)
        v=coordinate(L,q,N)
        w=tuple((a-c)%N for a,c in zip(x,v))
        assert all(a%M==0 for a in w)
        return q,w
    L=mat(2,2,lambda i,j:i==j)
    L=[[L[i][j]+M*rng.randrange(N//M) for j in range(2)]for i in range(2)]
    while True:
        P=[[rng.randrange(N) for j in range(2)]for i in range(2)]
        if (P[0][0]*P[1][1]-P[1][0]*P[0][1])%2:
            break
    Pinv=[[P[1][1],-P[0][1]],[-P[1][0],P[0][0]]]
    det=P[0][0]*P[1][1]-P[1][0]*P[0][1]
    Pinv=[[v*pow(det,-1,N)%N for v in row] for row in Pinv]
    for x in product(range(N),repeat=2):
        q,w=section(x,L)
        # transported generators in Q are P mod M, and new lifts are P L
        xp=coordinate(P,x,N)
        qp=tuple(v%M for v in xp)
        coeff=coordinate(Pinv,qp,M)
        val=coordinate(P,coordinate(L,coeff,N),N)
        wp=tuple((u-v)%N for u,v in zip(xp,val))
        assert (qp,wp)==(coordinate(P,q,M),coordinate(P,w,N))
    return N*N

if __name__=="__main__":
    count=0
    for n,D in product((3,4,5),range(1,4)):
        for _ in range(6):
            check_frame(n,D)
            count+=1
    print(f"Verified {count} pairs of marked loops ({count*8} steps), including their doubled gates")
    total=sum(check_quotient(b,s) for b in range(2,7) for s in range(1,b) for _ in range(2))
    print(f"Verified {total} label changes of nonsplit sections")
