"""Coefficient tests for the two identities in Lemma 14.1 and Eq. (17.2).

First compare the full coefficient lists for formal changes of variables
over rings mod 2^b. Second, check the jet identity in an artificial
two-dimensional commutative formal group with a polynomial logarithm.
None of the analytic comparison theorems are tested here.
Requires the adjacent check_jets.py and Python 3.9 or later.
"""
from itertools import product
from math import factorial
from random import Random
import check_jets as jets

rng = Random(143901)
p = jets.prime
J = jets.Jet


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def act(u, x):
    return tuple(sum(a * b for a, b in zip(row, x)) for row in u)


def multiply(u, v):
    return tuple(zip(*(act(u, x) for x in zip(*v))))


def value(P, x):
    return sum(a * x[0] ** i * x[1] ** j for (i, j), a in P.items())


def pairs(d):
    return [(i, j) for i in range(d + 1) for j in range(d + 1 - i)]


def change(P, U, v, chi, R, N):
    """Expand by multiplication so identities hold on formal coefficients."""
    Q = {}
    for (i,j), a in P.items():
        terms = {(0,0): a*pow(chi,R,N)}
        for l in [0]*i + [1]*j:
            new = {}
            for (r,s), x in terms.items():
                for u, w, b in [(0,0,-v[l]),(1,0,U[l][0]),(0,1,U[l][1])]:
                    h = r + u, s + w
                    new[h] = (new.get(h,0) + x*b) % N
            terms = new
        for index, x in terms.items():
            Q[index] = (Q.get(index,0) + x) % N
    return Q


def test_marks(b, d):
    N, R = 2**b, d+2
    def draw():
        return rng.randrange(N)
    def vec():
        return draw(), draw()
    def invertible():
        while True:
            u = vec(), vec()
            if (u[0][0]*u[1][1] - u[0][1]*u[1][0]) % 2:
                return u
    U, V = invertible(), invertible()
    chi, psi = draw()|1, draw()|1
    v, w = vec(), vec()
    l = rng.randrange(b)
    j = rng.randint(1,b-l)
    P = {q: ((1 << l)*draw()) % N for q in pairs(d)}
    first = change(P, U, v, chi, R, N)
    assert change(first,V,w,psi,R,N) == change(P,multiply(U,V),add(v,act(U,w)),chi*psi,R,N)
    c = tuple(-a for a in v)
    assert first[0,0] == value(P,c) * pow(chi,R,N) % N
    c1 = tuple(a + (x << j) for a,x in zip(c,vec()))
    assert (value(P,c) - value(P,c1)) % (1 << (l+j)) == 0
    # Compare to the scalar marking rule T_v followed by S_chi^{-1}.
    A = ((chi,0),(0,chi))
    I = ((1,0),(0,1))
    translated=change(P,I,v,1,R,N)
    assert change(P,A,v,chi,R,N) == {
        q:z*pow(chi,R+sum(q),N) % N for q,z in translated.items()}


def inv(a):
    return pow(a,-1,p)


def log_group(x):
    a = x[0] + x[1]**2
    return a, x[1]+a**3


def exp_group(x):
    b = x[1] - x[0]**3
    return x[0]-b**2, b


def log1p(x):
    return sum(((-1)**(j+1)*inv(j))*x**j for j in range(1,jets.R))


def exp(x):
    return 1+sum(inv(factorial(j))*x**j for j in range(1,jets.R))


def lagrange(d):
    """Return coefficients l_{a,j} of the Lagrange basis on 0,...,d."""
    polynomials = []
    for a in range(d+1):
        L = [1]
        for b in range(d+1):
            if b == a:
                continue
            L = [(x-b*y)*inv(a-b) % p for x,y in zip([0]+L,L+[0])]
        polynomials.append(L)
    return polynomials


def subst_torus(D, Z):
    assert all(sum(q[2:])==0 for q in D.c)
    return sum(v*Z[0]**q[0]*Z[1]**q[1] for q,v in D.c.items())


def test_jets(R,d,on_arc):
    jets.R = R
    tau = 31
    # A formal invertible substitute for the period matrix.
    omega_inverse = ((3,7),(2,5))
    a,b,u,v,s,t = jets.coords(3,11,7,17,5,2)
    X, delta = log_group((a,b)), log_group((u,v))
    Z = X if on_arc else (s,t)
    shift = (0,0) if on_arc else (12,41)
    P = {q:rng.randrange(p) for q in pairs(d)}
    if on_arc:
        P[0,0]=0
    target = J(value(P,add(act(omega_inverse,sub(X,Z)),shift)))
    # Independent logarithmic coordinates of the two torus entries
    # (1+Y'_j). Only their increments are used by the Taylor polynomials.
    Y = exp_group(add(X,delta))
    base = [1+y.c.get(jets.zero,0) for y in Y]
    angular = jets.coords(0,0)
    yind = [c*exp(tau*r)-1 for c,r in zip(base,angular)]
    lie = log_group(yind)
    # Recover every de Rham coefficient by evaluation at independent
    # constant Lie arguments. The same test then substitutes moving ones.
    samples={}
    for i,j in product(range(d+1),repeat=2):
        samples[i,j] = value(P, add(act(omega_inverse,sub(lie,(i,j))), shift))
    weights = lagrange(d)
    torus = [inv(tau)*log1p((1+y)*inv(c)-1) for y,c in zip(Y,base)]
    assert all(not a.c.get(jets.zero) for a in torus)
    result = J(0)
    W=add(Z,delta)
    for i,j in product(range(d+1),repeat=2):
        D=sum((f*(weights[r][i]*weights[l][j]) for (r,l),f in samples.items()), J(0))
        if i+j>d:
            assert not D.c
            continue
        result += subst_torus(D,torus)*W[0]**i*W[1]**j
    assert result.c == target.c
    if on_arc:
        assert not result.c
    else:
        assert result.c
        assert all(q[2]==q[3]==0 for q in result.c)
    return len(samples)


if __name__=="__main__":
    count = 0
    for b,d in product((1,2,4,9,15,21),range(1,7)):
        for _ in range(12):
            test_marks(b,d)
            count += 1
    print("Marking compositions and short-digit tests",count)
    count=0
    for R in range(2,6):
        n=sum(test_jets(R,d,on_arc) for d in range(1,R) for on_arc in (False,True))
        print("Order",R,"interpolation evaluations",n)
        count+=n
    print("Interpolation evaluations",count)
