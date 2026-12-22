"""Exact cancellation, interpolation and marked-position checks for the Gauss formula."""
from itertools import product
from math import comb
from fractions import Fraction


def interpolate(a, r, j):
    """Coefficients w_d with sum_d w_d C(a+i,d) = [i==j]."""
    row = [(-1) ** (d - j) * comb(d, j) if d >= j else 0 for d in range(r+1)]
    for d in reversed(range(r+1)):
        row[d] -= sum(row[k] * comb(a, k-d) for k in range(d+1, r+1))
    return row


count = 0
for a in (0, 1, 13, 207, 2**13, 10**8+7):
    for r in range(19):
        for j in range(r+1):
            coeffs = interpolate(a, r, j)
            for i in range(r+1):
                assert sum(c*comb(a+i,d) for d,c in enumerate(coeffs)) == (i==j)
                count += 1


def line(p, q):
    """Interpolation after cancellation, with l=q and product (1+X)(1-X)."""
    for k in range(2*q+1):
        lo, hi = max(k-q,0), min(k,q)
        for i in range(lo,hi+1):
            weights = interpolate(lo,hi-lo,i-lo)
            actual = 0
            for d, w in enumerate(weights):
                # Each marked position contributes X(1-X).
                coeff = 0
                for b in range(d+1):
                    a2 = k-d-b
                    if a2 >= 0 and a2%2 == 0:
                        coeff += (-1)**(a2//2+b) * comb(q-d,a2//2)*comb(d,b)
                actual += w*comb(q,d)*coeff
            expected = (-1)**(k-i)*comb(q,i)*comb(q,k-i)
            assert (actual-expected)%p == 0
            yield (k%2 == 1 and actual%p != 0)


recovered = list(val for p in (2, 3, 5, 7, 17, 31) for q in range(1,19) for val in line(p,q))
assert sum(recovered) > 100
print(count, "interpolation entries over Z;",len(recovered), "marked contributions,", sum(recovered), "restored nonzero terms of absent odd degrees")


def multiply(f,g,p):
    ans = [0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            ans[i+j] += x*y
    return tuple(a%p if p else a for a in ans)


def growth(start, p, n):
    t = Fraction(3,5)
    target = sum(t**next(i for i,v in enumerate(f) if v) for f in start)
    powers = {(1,):1}
    answers = []
    for l in range(1,n+1):
        nxt = {}
        for f,mult in powers.items():
            for g in start:
                fg = multiply(f,g,p)
                nxt[fg] = nxt.get(fg,0)+mult
        powers = nxt
        assert sum(powers.values()) == len(start)**l
        ranks = [sum(m for f,m in powers.items() if f[i]) for i in range(len(next(iter(powers))))]
        val = max(t**i*r for i,r in enumerate(ranks))
        assert target**l <= val*len(ranks)
        assert val <= target**l
        answers.append(val)
    return target, answers


for p in (0,2,3,5,17):
    T = [(1,1),(0,1)]
    U = [(1,-1),(1,-1),(0,-1)]
    V = [multiply(a,b,p) for a,b in product(T,U)]
    t, A = growth(T,p,12)
    u, B = growth(U,p,12)
    v, C = growth(V,p,12)
    assert t*u==v==Fraction(104,25)
    assert A[0]*B[0] == Fraction(12,5)
    assert C[0] == Fraction(54,25)
    print("characteristic",p,"single-copy", C[0],"<",A[0]*B[0], "limit", v)
