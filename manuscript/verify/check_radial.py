"""Finite audits of the marked-disk estimate. Python 3, standard library."""
from fractions import Fraction
from itertools import product
from math import comb
from random import Random


def val_int(n, prime):
    assert n
    n = abs(n)
    answer = 0
    while n % prime == 0:
        n //= prime
        answer += 1
    return answer


def val(x, prime):
    return val_int(x.numerator, prime) - val_int(x.denominator, prime)


def binomials(x, length):
    y = Fraction(1)
    yield y
    for j in range(1, length):
        y *= (x - j + 1) / j
        yield y


def check_costs():
    total = 0
    for e in (1, 2, 3, 5, 7, 8, 9, 12, 25, 49, 128, 960):
        for a in range(-23, 24):
            exponent = Fraction(a, e)
            for j, w in enumerate(binomials(exponent, 72)):
                if not w:
                    continue
                for p in (2, 3, 5, 7, 11):
                    penalty = (j * (val_int(e, p) * (p - 1) + 1)
                               if e % p == 0 else 0)
                    assert (p - 1) * val(w, p) >= -penalty
                    if a == 1 and e == p and j:
                        assert val(w, p) == -j - sum(
                            j // p ** k for k in range(1, 8)
                        )
                    total += 1
    print(total, "binomial cost checks")


def check_layers():
    rng = Random(53621)
    total = 0
    for p, d, j in product((2, 3, 5), (1, 2, 3, 7), range(1, 9)):
        for _ in range(20):
            a, b = [[[rng.randrange(p**3) for _ in range(d)]
                     for _ in range(d)] for _ in range(2)]
            def mat(u, level):
                return [[int(i == k) + p**level * u[i][k]
                         for k in range(d)] for i in range(d)]
            def mul(u, v):
                return [[sum(x * y for x, y in zip(row, col)) % p**(j+1)
                         for col in zip(*v)] for row in u]
            x, y, z = mat(a, 1), mat(b, j), mat(a, j)
            assert mul(x, y) == mul(y, x)
            digits = [[(a[i][k] + b[i][k]) % p
                       for k in range(d)] for i in range(d)]
            assert mul(z, y) == mat(digits, j)
            total += 1
    print(total, "matrix layer checks")


def check_lines():
    # A finite residue torus large enough to recover each weighted slice
    # by the orthogonality of all its distinct multiplicative characters.
    p = 7
    units = range(1, p)
    rng = Random(95677)
    total = 0
    for e in (1, 2, 4, 11, 64):
        terms = {a: rng.randrange(p)
                 for a in product(range(3), range(3), range(-1, 3), range(-2, 2))}
        slices = {}
        for a, b in terms.items():
            q = e * (a[0] + a[1]) + a[2] + a[3]
            slices.setdefault(q, {})[a] = b
        recovered = dict.fromkeys(terms, 0)
        for units4 in product(units, repeat=4):
            def monomial(a):
                h = 1
                for xi, exponent in zip(units4, a):
                    h = (h * pow(xi, exponent, p)) % p
                return h
            for fiber in slices.values():
                chars = {a: monomial(a) for a in fiber}
                value = sum(chars[a] * v for a, v in fiber.items()) % p
                for a, c in chars.items():
                    recovered[a] += value * pow(c, -1, p)
        for a in terms:
            assert recovered[a] * pow((p-1)**4, -1, p) % p == terms[a]
            total += 1
    print(total, "recovered multivariate Laurent coefficients")


def check_recentering():
    # Check the Taylor germs of a Kummer branch on overlap before passing
    # to any limit in the binary level. Higher omitted terms vanish mod p^m.
    total = 0
    m = 13
    for p, n, t in product((3, 5, 11, 13), (1, 2, 5, 17, 80), (1, -1, 8)):
        q, modulus = t * p, p**m
        c = [x.numerator * pow(x.denominator, -1, modulus) % modulus
             for x in binomials(Fraction(1, 2**n), 2*m)]
        root = sum(c[h] * q**h for h in range(m)) % modulus
        assert root % p == 1 and pow(root, 2**n, modulus) == (1+q) % modulus
        for i in range(m+1):
            translated = sum(comb(i+h, i) * c[i+h] * q**h for h in range(m))
            direct = root * c[i] * pow(1+q, -i, modulus)
            assert (translated - direct) % modulus == 0
            total += 1
    print(total, "translated Kummer jet checks")


if __name__ == "__main__":
    check_costs()
    check_layers()
    check_lines()
    check_recentering()
