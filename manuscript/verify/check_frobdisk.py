"""Finite scalar and tensor calculations for frobdisk.tex, Python 3.10+.

We work over the integers with a weighted Gauss valuation. The two infinite
arithmetic inputs (torsion orbits and algebraic model estimates) need proof
and are not tested by these finite polynomial identities.
"""
from itertools import product
from math import comb


def val(a, p):
    assert a
    r = 0
    while a % p == 0:
        a //= p
        r += 1
    return r


def weight(f, e, p):
    """Return e times v, and the largest minimizer."""
    assert f
    m, d = min((e*val(a,p)+i,-i) for i, a in f.items() if a)
    return m, -d


def linear(*pairs):
    h = {}
    for c, f in pairs:
        for m, a in f.items():
            h[m] = h.get(m,0) + c*a
    return {m:a for m,a in h.items() if a}


def times(f,g):
    h = {}
    for i,a in f.items():
        for j,b in g.items():
            h[i+j] = h.get(i+j,0)+a*b
    return {m:a for m,a in h.items() if a}


def sigma(f,q):
    return {q*i:a for i,a in f.items()}


def recurrence(f,q,poly):
    h = {}
    for a in reversed(poly):
        h = linear((1,sigma(h,q)),(a,f))
    return h


def eisenstein_test():
    """Include wildly ramified examples with e unbounded and small different.

    E=t^e+p+p^H t, G=(t^e+p)^N-(-p^H t)^N.
    Exact divisibility by E follows from the difference of two powers.
    """
    cases = 0
    for p,n in product((2,3,5,7),range(1,12)):
        e=p**n
        for H,N in product(range(1,n+1),range(1,14)):
            E={e:1,0:p,1:p**H}
            assert weight(E,e,p)==(e,e)
            diff={e-1:e,0:p**H}
            assert weight(diff,e,p)[0]==H*e
            G=linear((1,{i*e:comb(N,i)*p**(N-i) for i in range(N+1)}),
                     (-1,{N:(-p**H)**N}))
            assert weight(G,e,p)==(N*e,N*e)
            d=min(val(i*a,p) for i,a in G.items() if i)
            assert d>=min(n,N*H)
            for j in (1,N,N+1,N+3):
                if N<d-(2*H+3)*j:
                    assert weight(G,e,p)[1]>=j*e
                cases += 1
    return cases


def tensor_checks():
    """P(X)=X^2-aX+q. The j-th tensor power has eigenvalues
    alpha^i beta^(j-i) of multiplicity binom(j,i).
    Form the characteristic polynomials over Z via paired factors.
    """
    checks=0
    for p,degree in product((2,3,5,7),(1,2)):
        q=p**degree
        for a in range(-3,4):
            if a*a>4*q:
                continue
            power=[2,a]
            for j in range(6):
                power.append(a*power[-1]-q*power[-2])
            for j in range(1,5):
                Q={0:1}
                for i in range(j//2+1):
                    if 2*i==j:
                        f={1:1,0:-q**i}
                    else:
                        f={2:1,1:-q**i*power[j-2*i],0:q**j}
                    for _ in range(comb(j,i)):
                        Q=times(Q,f)
                assert max(Q)==2**j and Q[2**j]==1
                assert abs(Q[0])==q**(j*2**(j-1))
                b=[3,-1]
                c=[1,2]
                for _ in range(2**j+3):
                    b.append(a*b[-1]-q*b[-2])
                    c.append(a*c[-1]-q*c[-2])
                for i in range(j+1):
                    for start in range(5):
                        assert sum(A*b[m+start]**i*c[m+start]**(j-i)
                                   for m,A in Q.items())==0
                        checks+=1
    return checks


def degree_test():
    """A finite truncation of a solution to (sigma-p)u=0."""
    checks=0
    for p,f in product((2,3,5,7),(1,2)):
        q=p**f
        M=24
        b={q**i:p**(M-i) for i in range(M+1)}
        for e in (q**20, q**21, (q-1)*q**22, q**23):
            for d in (1,2,3):
                F={0:1}
                for _ in range(d):
                    F=times(F,b)
                v,m=weight(F,e,p)
                Q=[-p**d,1]
                err=recurrence(F,q,Q)
                assert weight(err,e,p)[0]>v+e*d
                assert m*(q-1)<=d*e*q
                if e==(q-1)*q**22:
                    assert m*(q-1)==d*e*q
                checks+=1
    return checks


if __name__=="__main__":
    print("Eisenstein comparisons",eisenstein_test())
    print("Tensor recurrences",tensor_checks())
    print("Weighted degree bounds including equality",degree_test())

