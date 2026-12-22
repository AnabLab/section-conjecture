"""Exact rational checks of the weight projections and example contact orders.

Standard Python. Neither p-adic convergence nor the geometric uniformity theorem
is a consequence of these finite computations.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb


def trim(x):
    x = [Q(c) for c in x]
    while x and not x[-1]:
        x.pop()
    return x


def add(x,y,sign=1):
    v = [0]*max(len(x),len(y))
    for i,c in enumerate(x):
        v[i] += c
    for j,c in enumerate(y):
        v[j] += sign*c
    return trim(v)


def times(x,y):
    v = [0]*(len(x)+len(y))
    for i,c in enumerate(x):
        for j,d in enumerate(y):
            v[i+j] += c*d
    return trim(v)


def divide(x,y):
    x = trim(x)
    y = trim(y)
    assert y
    u = [0]*max(0,len(x)+1-len(y))
    while len(x)>=len(y):
        i = len(x)-len(y)
        u[i] = x[-1]/y[-1]
        x = add(x,[0]*i + [c*u[i] for c in y],-1)
    return trim(u), x


def project(z,fac):
    a,rem = divide(z,fac)
    assert not rem
    # p=a*b with b deg<deg(fac) and p = 1 mod fac
    u,v = a,fac
    x,y = [1],[]
    while v:
        k,r = divide(u,v)
        x,y = y,add(x,times(k,y),-1)
        u,v = v,r
    assert len(u)==1
    return times(a,[q/u[0] for q in x])


def characteristic(q,t,j):
    # q-Weil quadratic X^2-tX+q. Tensor all ordered factors.
    trace = [2,t]
    for _ in range(j):
        trace.append(t*trace[-1]-q*trace[-2])
    z = [1]
    for i in range(j//2+1):
        if 2*i == j:
            p = [-q**i,1]
        else:
            p = [q**j,-q**i*trace[j-2*i],1]
        for _ in range(comb(j,i)):
            z = times(z,p)
    return z


def test_projections():
    count = 0
    for p,t,a,d in product((2,3,5),range(-2,3),(1,2,3),(2,3)):
        trace = [2,t]
        for _ in range(a):
            trace.append(t*trace[-1]-p*trace[-2])
        q = p**a
        facs = [characteristic(q,trace[a],j) for j in range(d+1)]
        z = [1]
        for f in facs:
            z = times(z,f)
        assert len(z) == 2**(d+1)
        proj = [project(z,f) for f in facs]
        b = [4,17]
        for _ in range((len(z)+5)*a):
            b.append(t*b[-1]-p*b[-2])
        vals = [sum((j+1)*x**j for j in range(d+1)) for x in b[::a]]
        for i,e in enumerate(proj):
            for j,f in enumerate(facs):
                assert divide(e,f)[1] == ([1] if i==j else [])
            for u in range(4):
                assert sum(c*vals[u+r] for r,c in enumerate(e)) == (i+1)*b[u*a]**i
                count += 1
    print('Exact projections onto individual weights',count)


def test_orders():
    # At an ordinary hyperelliptic point use x as local parameter near x=0.
    # At a simple branch point x=s^2. The respective pullbacks of
    # dx/y and x dx/y are a unit and x times that unit.
    # Compute for y^2=(1+x+x^(2g+2)) and y^2=x(1+x^(2g)).
    examples = 0
    for g,e in product(range(2,8),(1,2)):
        poly = [0,1]+[0]*(2*g)+[1] if e==1 else [0]*(4*g)+[1]
        u = [Q(1)]
        for j in range(1,12):
            v = times(times(u,u),add([1],poly))
            u.append(-v[j]/2 if len(v)>j else Q(0))
        assert times(times(u,u),add([1],poly))[:12] == [1]+[0]*11
        orders = []
        for j in range(g):
            coeffs = [0] + [e*c/Q(i+1) for i,c in enumerate([0]*(j*e)+u)]
            orders.append(next(i for i,c in enumerate(coeffs) if c))
        assert orders[0] == 1 and orders[1] == (2 if e==1 else 3)
        examples += 1
    print("Example formal contact orders",examples)


if __name__ == '__main__':
    test_projections()
    test_orders()
