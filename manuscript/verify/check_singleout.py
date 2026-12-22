"""One output and three copies. Exact finite tests in standard Python 3.

Checks the group identity with coupled and nonsplit variables, a rank
model with a logarithm input and the two Taylor junctions. The code
makes no claim to check the analytic comparison in the paper.
"""
from itertools import combinations_with_replacement, product
from math import comb
from functools import reduce
from operator import mul


def plus(x, y, m):
    return tuple((a + b) % m for a, b in zip(x, y))


def combine(h, k, m):
    return frozenset(plus(x, y, m) for x in h for y in k)


def grade(h, n):
    # Direct intersections with the flag of slots 2,3,1
    first = {x[n:2*n] for x in h if not any(x[:n]) and not any(x[2*n:])}
    second = {x[2*n:] for x in h if not any(x[:n])}
    third = {x[:n] for x in h}
    assert len(first)*len(second)*len(third) == len(h)
    return frozenset(x+y+z for x,y,z in product(third, first, second))


def test_group(wire, levels, ratio):
    # c, h are the constant and nonconstant coefficients.
    # K is a free variable in every named test. The surjection has
    # a possibly nontrivial kernel even over other wire types.
    n = len(wire)
    norm = 1 << levels[-1]
    m = norm * ratio
    z = frozenset({(0,)*n})

    def test(free='', pair=False, j=0, cond=False):
        def good(x):
            a = dict(zip(wire, x))
            for key, val in a.items():
                if key == 'N' and pair:
                    if (val+a['X']) % norm:
                        return False
                elif key not in free+'K' and val % norm:
                    return False
                if key in 'ch':
                    depth = levels[j + int(cond and key == 'c')]
                    if val % (1 << depth):
                        return False
            return True
        return frozenset(x for x in product(range(m), repeat=n) if good(x))

    def phi(x, y, zz):
        u = plus(x, y, m)
        return plus(u, zz, m) + x + u

    a = frozenset(phi(x,y,w) for x,y,w in product(
        test('hXI', pair=True), test('cTN'), z))
    b = [frozenset(phi(x,y,w) for x,y,w in product(
        test('chI'), z, test('XTO')))]
    for j in range(1, len(levels)-1):
        b.append(frozenset(x*3 for x in test('chI', j=j)))
        assert b[-1] <= b[-2]
    b.append(frozenset({(0,)*(3*n)}))
    f = [combine(a,b[0],m)] + [combine(a & c, d, m)
                               for c,d in zip(b,b[1:])]
    expected = frozenset(x+y+w for x,y,w in product(
        test(wire), test('c'), test('XT')))
    assert grade(f[0], n) == expected
    for j, s in enumerate(f[1:]):
        d = test('chI', j=j, cond=True)
        assert s == frozenset(3*x for x in d)
        g = grade(s, n)
        assert g == frozenset(x+(0,)*(2*n) for x in d)
        assert g <= expected
        expected = g
    return sum(map(len, f))


def groups():
    cases = 0
    total = 0
    for levels in ((0,1),(0,2),(0,1,2),(0,1,3),(0,2,3),
                   (0,1,2,3),(0,1,2,4),(0,2,3,4)):
        for wire in ('XNT' if levels[-1] == 1 else 'TI', 'XN', 'h', 'c',
                     'I', 'K', 'T', 'O', 'hc' if levels[-1] <= 3 else 'cI'):
            for ratio in (1, 2):
                if len(wire)*(levels[-1] + ratio-1) > 5:
                    continue
                cases += 1
                total += test_group(wire,levels,ratio)
    print('Flags:',cases,'finite cases,',total,'elements in convolved flags')


# Truncated multivariate jets for the rank check.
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


def log_powers(t,t0,count):
    # log(1+t) - log(1+t0), normalized by a unit.
    v=(t-t0)*pow(1+t0,-1,prime)
    w=sum((v**j)*((-1)**(j+1)*pow(j,-1,prime)) for j in range(1,R))
    return [w**j for j in range(count)]

def jets(t0,theta,d,arc):
    # The extra H equation is s=x+delta.
    # Arc coordinates u=t, v=t^2+(t-theta)^R*t, w=uv.
    # At the common point the two equations are v-u^2=w-uv=0.
    u0=t0 if arc else 3
    b0=u0*u0+((u0-theta)**R*u0 if arc else 0)
    c0=t0 if arc else 1
    x,y,z,delta,s,t=coords(u0,b0,u0*b0,11,u0+11,c0)
    X=[x,y,z]
    arcY=t*t+(t-theta)**R*t
    A=monomials(X,R)
    At=monomials([t,arcY,t*arcY],R)
    H=[(s-x-delta)*f for f in monomials([x,y,z,delta,s],R)]
    I=[(y-x*x)*f for f in A]+[(z-x*y)*f for f in A]
    It=[(t-theta)**R*t*f for f in At]+[Jet(0) for f in At]
    L1=y-(s-delta)**2-(s-delta-theta)**R*(s-delta)
    L2=z-y*(s-delta)
    P=monomials([L1,L2],d+1)
    T=log_powers(t,c0,R)
    unit=t+2*delta+5
    assert unit.c[zero]

    def raw(rows,i):
        return rank([(f,) for f in rows],i)
    checks=0
    for i in range(1,R+1):
        h=comb(5+i-1,5)-comb(4+i-1,4)
        assert raw(H,i)==h
        n=comb(3+i-1,3)
        if arc:
            G=P[1:]+[a-b for a,b in zip(A,At)]+[a-b for a,b in zip(I,It)]
            for rows,cost in [(G,n-1),(P[:1]+T+At,i)]:
                assert raw(H+rows,i)<=h+cost
                assert raw([unit*f for f in H+rows],i)==raw(H+rows,i)
                checks+=1
        else:
            assert raw(H+P+I,i)<=h+n
            for rows,cost in [(I,n-i),(P[:1],1),(A+T,n+i-1)]:
                assert raw(H+rows,i)==h+cost
            checks+=4
    return checks

def upper(order,center):
    global R
    R=2*order
    (t,)=coords(center)
    T=log_powers(t,center,order)
    for i in range(order+1,2*order):
        rows=[((t+13)*f,) for f in T[i-order:]]
        assert rank(rows,i)==2*order-i
    R=order
    return order-1

def times(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h

def shift(f,center):
    return [sum(f[j]*comb(j,i)*center**(j-i) for j in range(i,len(f)))
            for i in range(len(f))]

def junction(order,theta,n):
    # Test exact integer Taylor coefficients, with t=z-1.
    # The second series is divisible by (t-theta)^order.
    f=[(-2)**i+3*i for i in range(n+order+4)]
    for at,g in [(1,[(-1)**order*comb(i+order-1,i) for i in range(n+1)]),
                 (theta,None)]:
        power=shift([0]*order+[1],-at)
        target=f if g else times(power,f)
        bracket=times(g,f)[:n+1] if g else f[:n+1]
        change=times(power,bracket)
        inz=shift(change,-1)
        assert shift(inz,at+1)[:order]==[0]*order
        assert shift(inz,1)[:n+1]==target[:n+1]
        for r in range(order):
            # For the r-th derivative all coefficients of degrees <=n-r agree.
            assert [comb(i,r)*change[i] for i in range(r,n+1)]==[
                comb(i,r)*target[i] for i in range(r,n+1)]
    return 2

if __name__=='__main__':
    groups()
    for R in range(2,6):
        low=sum(jets(t,theta,d,arc) for t,theta in ((7,8),(4,9))
                for d in sorted({1,R-1}) for arc in (False,True))
        high=sum(upper(R,t) for t in (7,4,1))
        print("order",R,"rank checks",low,"extra upper-step checks",high)
    print("Truncation checks",sum(junction(r,theta,n) for r in range(1,9)
          for theta in (3,5,9,-7) for n in (9,19,29)))

