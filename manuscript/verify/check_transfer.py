"""Finite checks for the two-window comparison in transfer.tex.

Model the two axes by free full lattices over Z_(3) in Q^n.
Use exact arithmetic. The last test is a combinatorial calculation
with the three-coordinate arguments on nested intervals.
No analytic comparison follows from these checks.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

random = Random(212181)
p = 3

def ordp(x):
    if not x:
        return 10**6
    a = x.numerator
    b = x.denominator
    t = 0
    while a % p == 0:
        a //= p
        t += 1
    while b % p == 0:
        b //= p
        t -= 1
    return t

def lattice(n):
    a = [[Q(int(i == j)) * Q(p) ** random.randrange(-4,5)
          for j in range(n)] for i in range(n)]
    for _ in range(3*n):
        i,j = random.sample(range(n),2)
        b = random.choice((-2,-1,1,2)) * Q(p)**random.randrange(-2,3)
        for row in a:
            row[i] += row[j]*b
    return a

def kron(a,b):
    return [[x*y for x in u for y in v] for u in a for v in b]

def flag_basis(a):
    """Rows generate a lattice. Eliminate coordinates in flag order."""
    a = [row[:] for row in a]
    n = len(a)
    for i in range(n):
        j = min(range(i,n),key=lambda j:ordp(a[j][i]))
        a[i],a[j] = a[j],a[i]
        assert a[i][i]
        for k in range(i+1,n):
            if not a[k][i]:
                continue
            ratio = a[k][i]/a[i][i]
            assert ordp(ratio) >= 0
            a[k][i:] = [x-ratio*y for x,y in zip(a[k][i:],a[i][i:])]
    return a

def windows(a,m):
    a = flag_basis(a)
    return [[row[i:i+m] for row in a[i:i+m]] for i in range(0,len(a),m)]

def included(a,b):
    """Test inclusion into a triangular basis."""
    n = len(a)
    for v in a:
        w = v[:]
        for i in range(n):
            t = w[i]/b[i][i]
            if ordp(t) < 0:
                return False
            w[i:] = [x-t*y for x,y in zip(w[i:],b[i][i:])]
        assert not any(w)
    return True

def equal(a,b):
    return included(a,b) and included(b,a)

def scale(a,d):
    return [[Q(p)**d*x for x in row] for row in a]

lex = 0
counter = 0
for P,m in [(2,1),(2,2),(3,1),(3,2)]:
    n=P*m
    perm = [(i*m+s)*n+j*m+t for i,j in product(range(P),repeat=2)
            for s,t in product(range(m),repeat=2)]
    for attempt in range(14):
        a,b = lattice(n),lattice(n)
        x,y = windows(a,m),windows(b,m)
        ab = kron(a,b)
        joint = [[row[j] for j in perm] for row in ab]
        xy = windows(joint,m*m)
        for (i,j),actual in zip(product(range(P),repeat=2),xy):
            expected = kron(x[i],y[j])
            assert equal(actual,expected)
            lex+=1
        if m>1:
            wrong = windows(ab,m*m)
            if any(not equal(u,v) for u,v in zip(wrong,xy)):
                counter+=1
assert counter>0
print('Exact lexicographic subquotients',lex)
print('Distinct results with unpermuted coordinates',counter)

# The cross term for two random inputs need not be zero. Changing
# both centered references leaves it unchanged. Test in a flat
# carrying two private coordinates plus one shared central one.
crosschecks = 0
for t in range(1,9):
    for _ in range(750):
        z,w,c,d = [random.randrange(-15,16) for _ in range(4)]
        e,f = [random.randrange(2) for _ in range(2)]
        square = (z-t*e)**2+(w-t*f)**2+(c+d)**2
        base = z*z+w*w+(c+d)**2
        assert t*t*(e+f)+base-square == 2*t*(z*e+w*f)
        crosschecks += 1
print('Center cancellations',crosschecks)

interior=0
for P in range(2,37):
    for _ in range(50):
        B = [sorted(random.randrange(-500,500) for _ in range(P)) for _ in range(4)]
        for j in range(P):
            sq = [sum((b[i]-b[j])**2 for b in B) for i in range(P)]
            total = sum(sq)
            for i,y in enumerate(sq):
                assert y*min(i+1,P-i) <= total
                interior += 1
print('Ordered-window estimates',interior)


# The mixed coordinates in Section 7.1 are missed on a single axis.
def first_freq_exponents(a,b):
    # Concatenation of the two diagonal blocks gives the image
    # since 2 is an odd-prime unit.
    return [min(i,j) for i,j in zip(a,b)]
def power2(a):
    return [i+j for i,j in product(a,a)]
u,v = [-1,1],[1,-1]
assert sum(u)==sum(v)==0
true_square = power2(first_freq_exponents(u,v))
coupled = first_freq_exponents(power2(u),power2(v))
assert true_square==[-2]*4 and coupled==[-2,0,0,-2]
print('Valuation of the mixed-coordinate index',sum(coupled)-sum(true_square))

