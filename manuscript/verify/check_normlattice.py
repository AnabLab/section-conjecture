"""Finite traces in three nonlinear coordinates. Only the standard library is used.

Use the multiplicative logarithm, a height two p-typical series, and the
additive logarithm, in parameters
 U=x+y+x^2, V=x+2y+y^2, W=x+z+x^p+y^3.
The linear matrix is unimodular. We leave that matrix on the output to
display the three expected elementary divisors directly. Newton sums use
the Eisenstein equation, independently of formal logarithm coefficients.
"""
from functools import lru_cache
from math import comb
from itertools import product


def valuation(x, p):
    assert x != 0
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def integer_log(m, p):
    k = 0
    while m >= p:
        m //= p
        k += 1
    return k


def rank_mod(columns, p):
    basis = {}
    for col in columns:
        v = [x % p for x in col]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i in basis:
                v = [(a - v[i] * b) % p for a, b in zip(v, basis[i])]
            else:
                inv = pow(v[i], -1, p)
                basis[i] = [(v0 * inv) % p for v0 in v]
                break
    return len(basis)


@lru_cache(None)
def direction(p, M, x, y, z):
    """Return numerator vector times degree in all three formal series."""
    v = [[0] * 3 for _ in range(M + 1)]
    u1, u2 = x + y, x*x
    last = 0
    prev = 0
    for j in range(1, M+1):
        numerator = u1 if j == 1 else 2*u2 if j == 2 else 0
        v[j][0] = numerator - u1*last - u2*prev
        prev, last = last, v[j][0]
    a, b = x + 2*y, y*y
    q, denom = 1, 1
    while q <= M:
        for r in range(min(q, M-q)+1):
            num = (q+r) * comb(q, r) * a**(q-r) * b**r
            assert num % denom == 0
            v[q+r][1] += num // denom
        q *= p**2
        denom *= p
    v[1][2] = x + z
    v[p][2] += p*x**p
    v[3][2] += 3*y**3
    return v


def newton(e, coeffs, M, modulus):
    """Power traces of a root of X^e + sum a_i X^i."""
    s = [e]
    for j in range(1, M+1):
        val = -sum(a * s[j-e+i] for i, a in coeffs.items() if j-e+i > 0)
        val -= j * coeffs.get(e-j, 0)
        s.append(val % modulus)
    return s


def expected(n):
    return (1, 1 + (n+1)//2, 1+n)


def scaled(v, p, scales):
    for x, a in zip(v, scales):
        assert x % (p**a) == 0, (v, p, scales)
    return [x//(p**a) % p for x, a in zip(v, scales)]


def lattice(p, n, M):
    """Compute p^(n+1) C_i, 0<=i<=n, directly on each parameter axis."""
    cols = []
    for v in [(1,0,0), (0,1,0), (0,0,1)]:
        series = direction(p, M, *v)
        for i in range(n+1):
            vec = [p**(n+1-i)*num for num in series[p**i]]
            cols.append(scaled(vec, p, expected(n)))
    assert rank_mod(cols, p) == 3


def study(p, n, tame):
    e = p**n * tame
    M = max(p+3, (n+10)*e)
    # For j >= M and p^q <= j < p^(q+1), check
    # floor((d+j)/e) - q >= n+2 using even the tame different.
    q = integer_log(M, p)
    assert (e-1+M)//e - q >= n+2
    assert (e-1+p**(q+1))//e - (q+1) >= n+2
    assert (p-1)*p**(q+1) >= e  # all further intervals follow
    modulus = p**(n+2+q)
    lattice(p, n, M)
    sets = [{0: -p}]
    if e > 1:
        for t in sorted({1, e-1, max(1,e//p)}):
            for a in range(1,n+2):
                sets.append({0:-p, t:p**a})
    cases = 0
    full = 0
    columns = 0
    for coeffs in sets:
        d = min([e*(n+1)-1]+[e*valuation(t*val, p)+t-1
                               for t,val in coeffs.items() if t > 0])
        a = (d+1)//e - 1
        traces = newton(e, coeffs, M, modulus)
        cols = []
        for v in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(2,2,1),(2,1,1)]:
            series = direction(p, M, *v)
            for r in sorted(set(range(1,min(e,12)+1))|{e//p**i for i in range(n+1)}):
                value = [0,0,0]
                for j in range(1,M//r+1):
                    t = valuation(j, p)
                    den = p**t
                    # Compute the contribution allowing cancellations of p-powers.
                    for l in range(3):
                        num = traces[r*j] * series[j][l]
                        assert num % den == 0
                        value[l] += (num//den)*pow(j//den, -1, modulus)
                cols.append(scaled(value, p, expected(a)))
        if d == (n+1)*e - 1:
            assert rank_mod(cols, p) == 3, (p, n, tame, coeffs)
            full += 1
        cases += 1
        columns += len(cols)
    return cases, full, columns


if __name__ == "__main__":
    totals = [0,0,0]
    for p, limit in [(3,4),(5,3),(7,2)]:
        for n,tame in product(range(limit+1),(1,2)):
            outcome = study(p,n,tame)
            totals = [x+y for x,y in zip(totals, outcome)]
            direction.cache_clear()
    print("Eisenstein equations, maximal differents, traced input columns:", *totals)

