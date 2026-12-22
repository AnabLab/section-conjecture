"""Exact finite checks for orbitspec.tex. Run with Python 3, no packages.

CAT(0) metric calculations use a tree with an arbitrary number of arms.
Pasts and fills use lattices over Z_(p) by minimum valuation elimination.
This does not test the existence of thermal spaces or any analytic input.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(936187)
O = (0, Q(0))

def dist(x, y):
    return abs(x[1]-y[1]) if x[0] == y[0] else x[1]+y[1]

def variance_of(group, x):
    return sum(dist(x,y)**2 for y in group)/Q(len(group))

def star_bar(group):
    # On arm a the quadratic is const + t^2 - 2t E(sign_a(y) |y|).
    arms = set(y[0] for y in group)
    signed = [(sum(y[1] if y[0] == a else -y[1] for y in group)
               /Q(len(group)), a) for a in arms]
    length,a = max(signed)
    return (a,length) if length>0 else O

def exact_star():
    count = strict = 0
    for arms in range(2, 10):
        def point():
            return (rng.randrange(arms), Q(rng.randrange(9),rng.randrange(1,7)))
        for iteration in range(60):
            points = [point() for _ in range(rng.randrange(2,14))]
            z = star_bar(points)
            v = variance_of(points,z)
            w = point()
            assert dist(z,w)**2+v <= variance_of(points,w)
            pmean = sum(variance_of(points,x) for x in points)/len(points)
            assert pmean >= 2*v
            strict += (pmean > 2*v)
            step = rng.randrange(1,arms)
            orbit = [((z[0]+step*j)%arms,z[1]) for j in range(arms)]
            fixed = star_bar(orbit)
            assert dist(fixed,((fixed[0]+step)%arms,fixed[1])) == 0
            d2 = variance_of(orbit,z)
            assert 2*dist(fixed,z)**2 <= d2
            assert max(dist(z,x)**2 for x in orbit)<=2*d2
            count += 1
    assert strict > 100
    print("Star metrics", count, "strict pair-variance bounds", strict)

def exact_interiors():
    checks = 0
    for P in range(2,33):
        for run in range(6):
            # Go along one geodesic across the branch point.
            x = sorted(rng.randint(-40,40) for _ in range(P))
            group = [(0 if t<0 else 1,Q(abs(t))) for t in x]
            z = (rng.randrange(4),Q(rng.randrange(60),3))
            v = variance_of(group,z)
            for a in range(1,1+P//2):
                # Squared estimate with the harmless relaxation
                # (1+2/sqrt(k))^2 <= 2+8/k for exact rational arithmetic.
                assert max(dist(y,z)**2 for y in group[a-1:P+1-a]) <= (2+8*Q(P,a))*v
                checks += 1
    print("Interior interval bounds", checks)

p = 5
def val(x):
    if not x:
        return 10**8
    a,b = x.numerator,x.denominator
    s = 0
    while a%p == 0:
        a //= p
        s += 1
    while b%p == 0:
        b //= p
        s -= 1
    return s

def triangular(gens):
    # Rows generate the lattice. Each pivot eliminates that coordinate
    # using only p-integral operations. Later rows have zero earlier past.
    rows = [row[:] for row in gens]
    n = len(rows[0])
    for i in range(n):
        a = min(range(i,len(rows)),key=lambda l: val(rows[l][i]))
        rows[a],rows[i]=rows[i],rows[a]
        assert rows[i][i]
        for j in range(i+1,len(rows)):
            if rows[j][i]:
                r = rows[j][i]/rows[i][i]
                assert val(r)>=0
                rows[j][i:] = [u-r*v for u,v in zip(rows[j][i:],rows[i][i:])]
    assert all(not any(row) for row in rows[n:])
    return rows[:n]

def volume(gens):
    return -sum(val(row[i]) for i,row in enumerate(triangular(gens)))

def random_lattice(n):
    rows = [[Q(int(i==j))*Q(p)**rng.randrange(-3,4)
             for i in range(n)] for j in range(n)]
    for _ in range(2*n):
        i,j = rng.sample(range(n),2)
        f = rng.choice((1,-1,2,3))*Q(p)**rng.randrange(-2,3)
        for row in rows:
            row[i] += f*row[j]
    return rows

def test_pair(P,m,X,Y,i,j,q,perm):
    n = m*P
    a,b = i*m,j*m
    tau = Q(p)**q
    Y = [[tau*x for x in row] for row in Y]
    first = [row[a:a+m] for row in triangular(X)[a:a+m]]
    second = [[row[b+perm[u]] for u in range(m)]
              for row in triangular(Y)[b:b+m]]
    true = volume(first+second)-volume(first)

    # The same upper lattice is used for every coordinate in a full operand.
    lx = Q(p)**min(val(t) for row in X for t in row)
    ly = Q(p)**min(val(t) for row in Y for t in row)
    cols = [row+[Q(0)]*n for row in X]
    for lo,hi,c in [(a+m,n,lx),(n+b,2*n,ly)]:
        for l in range(lo,hi):
            y = [Q(0)]*(2*n)
            y[l] = c
            cols.append(y)
    neg = []
    pos = []
    for row in Y:
        y = [Q(0)]*n+row[:]
        neg.append(y[:])
        y[a:a+m] = [row[b+perm[u]] for u in range(m)]
        pos.append(y)
    got = volume(cols+pos)-volume(cols+neg)
    assert got == true and got>=0
    return got

def check_pasts():
    all_pairs = distinct = nonzero = 0
    for P,m in [(2,1),(2,2),(3,1),(3,2),(4,1),(4,2)]:
        for run in range(7):
            X,Y = random_lattice(P*m),random_lattice(P*m)
            for i,j in product(range(P),repeat=2):
                perm = rng.sample(range(m),m)
                got = test_pair(P,m,X,Y,i,j,rng.randrange(3),perm)
                distinct += int(i!=j)
                nonzero += int(got>0)
                all_pairs += 1
    assert distinct>200 and nonzero>60
    print("Pairs of pasts",all_pairs, "different pasts",distinct, "positive increments",nonzero)

if __name__ == "__main__":
    exact_star()
    exact_interiors()
    check_pasts()

