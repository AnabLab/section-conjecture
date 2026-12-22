"""Exact finite tests for the synchronized power construction.

We compare the sampled and the Laurent descriptions of the entire gate
over F_17. We also compute actual frequency subquotients of subspaces.
These tests do not address the analytic interpolation or limit arguments.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

p = 17

def rows(A, width):
    """Canonical row basis with increasing pivots over F_p."""
    B = [list(row) for row in A]
    assert all(len(v) == width for v in B)
    h = 0
    for col in range(width):
        i = next((i for i in range(h, len(B)) if B[i][col] % p), None)
        if i is None:
            continue
        B[h], B[i] = B[i], B[h]
        a = pow(B[h][col], -1, p)
        B[h] = [a*x % p for x in B[h]]
        for j, v in enumerate(B):
            if j != h and v[col] % p:
                B[j] = [(x - v[col]*y) % p for x, y in zip(v, B[h])]
        h += 1
    return tuple(map(tuple, B[:h]))

def window(basis, width, start, end):
    # Ordered RREF. Zero past means the coefficients of all rows
    # pivoting in the past must vanish.
    assert rows(basis, width) == basis
    return rows([v[start:end] for v in basis if not any(v[:start])], end-start)

def mulpoly(P, R):
    S = {}
    for a, x in P.items():
        for b, y in R.items():
            S[a+b] = (S.get(a+b, 0) + x*y) % p
    return {k: v for k, v in S.items() if v}

def value(P, z):
    return sum(c*pow(z, d, p) for d, c in P.items()) % p

# det V(z)=1 as a Laurent polynomial.
a = {1: 1, -2: 3}
b = {2: 2, -1: 4}
c = mulpoly(a, b)
c[0] = (c.get(0, 0)+1) % p
V = ((c, a), (b, {0: 1}))

def check(m, N, z0):
    omega = pow(3, (p-1)//N, p)
    assert pow(omega, N, p) == 1 and pow(omega, N//2, p) != 1
    scale = pow(N, -1, p)
    slot = list(product(range(2), repeat=m))
    d = len(slot)
    index = {x:i for i, x in enumerate(slot)}
    perms = [[index[tuple(x[i] for i in pi)] for x in slot]
             for pi in permutations(range(m))]
    coeff = {}
    for i, x in enumerate(slot):
        for j, y in enumerate(slot):
            P = {0: 1}
            for r, s in zip(x, y):
                P = mulpoly(P, V[r][s])
            for h in range(N):
                from_series = sum(c*pow(z0, d0, p) for d0, c in P.items()
                                  if d0 % N == h) % p
                from_samples = 0
                for l in range(N):
                    z = z0*pow(omega, l, p) % p
                    entry = prod(value(V[r][s], z) for r, s in zip(x, y))
                    from_samples += pow(omega, -l*h, p)*entry
                assert from_series == scale*from_samples % p
                coeff[i, j, h] = from_series
    for pi in perms:
        for (i, j, h), c0 in coeff.items():
            assert coeff[pi[i], pi[j], h] == c0
    # Image of a permutation-invariant subspace varying with frequency.
    joint = rows([[coeff[i, j, (l-q) % N] for l in range(N) for i in range(d)]
                  for q in range(N) for j, x in enumerate(slot)
                  if sum(x) <= q % (m+1)], N*d)
    assert 0 < len(joint) < N*d
    count = 0
    for length in (1, N//2):
        summ = 0
        for q in range(0, N, length):
            W = window(joint, N*d, q*d, (q+length)*d)
            summ += len(W)
            for pi in perms:
                WT = rows([[v[d*r+pi[i]] for r in range(length) for i in range(d)]
                           for v in W], length*d)
                assert WT == W
                count += 1
        assert summ == len(joint)
    return len(coeff), count

def nonfactorization():
    # The first frequency of the array of lines F_p*(1,z) at z=1,-1
    # is their sum. The joint array uses F_p*(1,z)^(tensor 2) at the
    # same two z values. Independent sampling would give dimension 4.
    dims = []
    for m in (1, 2):
        u = list(product(range(2), repeat=m))
        d = len(u)
        full = rows([[pow(z, sum(x)+h, p) for h in range(2) for x in u]
                     for z in (1,-1)], 2*d)
        W = window(full, 2*d, 0, d)
        dims.append(len(W))
    assert dims == [2, 2] and dims[1] < dims[0]**2
    return dims

def geometry():
    for m in range(1, 101):
        a = [Q(m+1, 2)-i for i in range(1,m+1)]
        assert sum(a) == 0
        assert all(a[i]+a[m-1-i] == 0 for i in range(m))
        assert all(a[i-1]-a[i] == 1 for i in range(1,m))
        assert sum(x*x for x in a) == Q(m*(m*m-1), 12)
    for m in range(1, 8):
        # Cross terms in a product law with nonzero mean.
        values = (-2, 1, 5)
        mean = Q(sum(values), len(values))
        square = Q(sum(x*x for x in values), len(values))
        empirical = Q(sum(sum(x)**2 for x in product(values, repeat=m)),
                      len(values)**m)
        assert empirical == m*square + m*(m-1)*mean**2

if __name__ == "__main__":
    geometry()
    ans = [check(m, N, z0) for m in range(1,5) for N in (2,4,8)
           for z0 in (1, 3)]
    print(sum(x for x,y in ans), "Fourier coefficients verified")
    print(sum(y for x,y in ans), "permutation and subquotient checks")
    print("first window, one and two copies", nonfactorization())
    print("tensor cross terms and balanced anchor constants passed")
