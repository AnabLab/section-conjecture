"""Finite character-space examples for Arbitrary lifts at a finite abelian level.

Use T=(Z/81)^2 and a coefficient field F_163 containing a primitive
81st root. Check the separating translates and the Vandermonde step
directly, allowing one of the original eigenvalues to vanish.
This does not test the logarithm conjecture or tower theorem.
"""
from itertools import combinations, product
from math import prod

p, a, b, n = 3, 1, 2, 4
N, q = p**n, 163
zeta = next(x for x in range(1, q) if pow(x, N, q) == 1 and pow(x, N//p, q) != 1)
points = [(0, 0), (1, 0), (0, 1)]
diff = [(x-s, y-t) for (x, y), (s, t) in combinations(points, 2)]


def move(i, v):
    # An element of SL_2 on the Tate module, written as the inverse of g_i.
    x, y = v
    return ((1+i*i)*x-i*y, -i*x+y)


def det(v, w):
    return v[0]*w[1]-v[1]*w[0]


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def val(d):
    assert d
    return next(k for k in range(1, 40) if d % p**k)-1


def matdet(m):
    v, w, t = m
    return sum(v[i]*(w[(i+1) % 3]*t[(i+2) % 3] -
                     w[(i+2) % 3]*t[(i+1) % 3]) for i in range(3))


def check():
    assert max(val(det(move(i, d), move(j, d))) for d in diff
               for i, j in combinations(range(4), 2)) == b
    count = 0
    direct_failure = 0
    for character in product(range(N), repeat=2):
        if all(x % p == 0 for x in character):
            continue
        # Nontriviality on p^(a+b)*T holds exactly for the primitive characters.
        valid = set(range(4))
        for d in diff:
            bad = {i for i in range(4)
                   if p**a * dot(character, move(i, d)) % N == 0}
            assert len(bad) <= 1
            valid -= bad
        assert valid
        count += 1
        original = [pow(zeta, dot(character, t), q) for t in points]
        j = next(j for j, z in enumerate(original) if z != 1)
        coeff = [-original[j], 0, 0]
        coeff[j] += 1
        assert sum(coeff) % q
        assert dot(coeff, original) % q == 0
        direct_failure += 1
        for i in valid:
            z = [pow(zeta, dot(character, move(i, t)), q) for t in points]
            m = [[pow(y, 1+j*p**a, q) for y in z] for j in range(3)]
            assert matdet(m) % q
            assert matdet(m) % q == (prod(z)*prod(y**(p**a)-x**(p**a)
                                                   for x, y in combinations(z, 2))) % q
            assert any(dot(coeff, row) % q for row in m)
    assert count == N**2 - (N//p)**2
    # A positive sum of three roots with cancellation, off the retained set.
    t = pow(zeta, N//p, q)
    assert (1+t+t*t) % q == 0
    print(f"{count} primitive characters over Z/{N}, all translates checked.")
    print(f"{direct_failure} coefficient choices killing the original character rescued.")


if __name__ == "__main__":
    check()
