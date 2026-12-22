"""Exact examples for tensor comparison over a function field.

The tests concern unequal jet orders in one dimension, and the two-position
case of the adelic inequality at scale log(2). No analytic limit is tested.
"""
from fractions import Fraction
from math import comb
from random import Random

rng = Random(2327621)


def rank_mod_p(a, p):
    n = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(n, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[n] = a[n], a[pivot]
        inv = pow(a[n][j], -1, p)
        a[n] = [(v * inv) % p for v in a[n]]
        for i in range(n+1, len(a)):
            k = a[i][j]
            if k:
                a[i] = [(v - k*w) % p for v,w in zip(a[i], a[n])]
        n += 1
    return n


def skew_jets(p, degree, pole):
    # z^degree=x. Multiply by the unit z^(degree*pole) at the fibre x=1.
    # The permitted Laurent polynomials now have degrees 0 through n-1.
    roots = [i for i in range(1, p) if pow(i, degree, p) == 1]
    assert len(roots) == degree
    n = 2*degree*pole+1
    count = 0
    for sample in range(7):
        slots = [0]*degree
        for j in range(n):
            slots[0 if sample == 0 else rng.randrange(degree)] += 1
        # Use Hasse coefficients in z - root, including in characteristic <= n.
        m = [[(comb(d, j)*pow(x, d-j, p)) % p if d >= j else 0
              for d in range(n)] for x, length in zip(roots, slots)
             for j in range(length)]
        assert rank_mod_p([row[:] for row in m[:-1]], p) == n-1
        assert rank_mod_p(m, p) == n
        count += 1
    return count


def add(f, g, p):
    h = f[:] + [0]*max(0, len(g)-len(f))
    for i, a in enumerate(g):
        h[i] = (h[i]+a) % p
    while h and not h[-1]:
        h.pop()
    return h


def mul(f, g, p):
    if not f or not g:
        return []
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] = (h[i+j]+a*b) % p
    return h


def ord_at(f, x, p):
    if not f:
        return 10**9
    if x is None:
        return 1-len(f)
    # Hasse derivatives of all degrees at x.
    return next(j for j in range(len(f))
                if sum(a*comb(i,j)*pow(x,i-j,p) for i,a in enumerate(f)
                       if i >= j) % p)


def invariant_factors(t, det, x, p):
    # Over the local DVR the smallest valuation and determinant determine
    # the two elementary divisors of an invertible two-by-two matrix.
    a = min(ord_at(f,x,p) for f in t)
    b = ord_at(det,x,p) - a
    assert b >= a
    return a,b


def mat_example(p, roots, exponent):
    finite = [0]+roots

    def polynomial():
        f = [1]
        for x in finite:
            for _ in range(rng.randrange(4)):
                f = mul(f, [(-x)%p,1], p)
        return f

    f, g = polynomial(), polynomial()
    t = [f,[],[],g]
    # Polynomial elementary operations preserve the determinant and all
    # finite valuations of the elementary divisors. Infinity can change.
    for i, j, k, l in [(0,2,1,3),(3,2,1,0),(2,0,3,1),(0,1,2,3)]:
        h = [rng.randrange(p) for _ in range(rng.randrange(1,5))]+[1]
        t[i] = add(t[i],mul(h,t[j],p),p)
        t[k] = add(t[k],mul(h,t[l],p),p)
    det = add(mul(t[0],t[3],p),[-u for u in mul(t[1],t[2],p)],p)
    assert det == mul(f,g,p)

    def pull(u):
        v = [0]*(1+exponent*(len(u)-1)) if u else []
        v[::exponent] = u
        return v

    pulled = [pull(u) for u in t]
    pulled_det = pull(det)
    height = 0
    ratio = Fraction(1)
    product_formula = 0
    lift_count = 0
    for x in finite+[None]:
        a,b = invariant_factors(t,det,x,p)
        height -= a
        product_formula += a+b
        if x is not None:
            assert (a,b) == tuple(sorted([ord_at(f,x,p),ord_at(g,x,p)]))
        z = (Fraction(2)**(-a)+Fraction(2)**(-b))/2
        assert z <= Fraction(2)**(-a)
        ratio *= z
        # Pull back by z = w^e. All nonzero finite points in use split.
        ys = [x] if x in (None,0) else [y for y in range(1,p) if pow(y,exponent,p)==x]
        ramification = exponent if x in (None,0) else 1
        assert ramification*len(ys) == exponent
        for y in ys:
            assert invariant_factors(pulled,pulled_det,y,p) == (a*ramification,b*ramification)
            lift_count += 1
    assert product_formula == 0
    assert 1 <= ratio <= 2**height
    return lift_count, int(1 < ratio < 2**height)


if __name__ == '__main__':
    jets = sum(skew_jets(p,d,m) for p in (7,13,17,37)
               for d in range(2,13) if (p-1)%d == 0 for m in (1,2,3))
    print("Unequal jet systems and one-row deletions",jets)
    p = 241
    roots = sorted({pow(x,12,p) for x in range(1,p)})[:4]
    tests = [mat_example(p,roots,exponent) for exponent in (2,3,4,6,12) for _ in range(20)]
    print("Polynomial matrices",len(tests),"strict comparisons",sum(t[1] for t in tests),
          "pullback pairs",sum(t[0] for t in tests))
