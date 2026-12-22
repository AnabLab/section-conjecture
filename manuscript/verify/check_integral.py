"""Finite test of Lemmas 21.4 and 21.5 in the integral operator revision.

The group acts on labels of three wires over Z/4. Use two output
coefficients and a constant source. At p=73, test both directions of
Taylor transport for the argument m=p^4*w on w=1,2. Compute directly
over (Z/p^e)[Gamma]. A separate test compares the action on the hub
and the three actions on the cloud for an actual operator, with the
correct mode transpose. The volume and asymptotic results are not tested.
"""
from itertools import product
from math import comb
from collections import defaultdict

p, e, n, modes = 73, 5, 4, 4
modulus = p**e
identity = (0, 0, 0)
labels = list(product(range(n), repeat=3))
one = {identity: 1}


def compose(g, h):
    t, b, c = g
    u, d, f = h
    return (t+u) % n, (b+d+c*u) % n, (c+f) % n


def operate(g, x):
    t, b, c = g
    a, l, z = x
    return a, (l+t*a) % n, (z+b*a+c*l) % n


def inverse(g):
    t, b, c = g
    return -t % n, (c*t-b) % n, -c % n


def root(a, order, primitive=False):
    u = next(x for x in range(1, p) if pow(x, order, p) == a % p
             and (not primitive or pow(x, order//2, p) != 1))
    for i in range(1, e):
        u = next(x for x in (u+j*p**i for j in range(p))
                 if pow(x, order, p**(i+1)) == a % p**(i+1))
    return u


zeta = root(1, n, True)
Ninv = pow(n, -1, modulus)


def accumulate(terms):
    out = defaultdict(int)
    for g, coeff in terms:
        out[g] += coeff
    return {g: value % modulus for g, value in out.items() if value % modulus}


def times(a, b):
    return accumulate((compose(g, h), v*w) for g, v in a.items() for h, w in b.items())


def polytimes(a, b):
    return [accumulate((g, v) for i in range(r+1)
                       for g, v in times(a[i], b[r-i]).items())
            for r in range(modes)]


def binomial(a, r):
    value = 1
    for j in range(1, r+1):
        value = (value * (a+1-j) * pow(j, -1, modulus)) % modulus
    return value


def powers(g):
    result = [identity]
    for _ in range(n):
        result.append(compose(g, result[-1]))
    assert result.pop() == identity
    return result


def spectral(g, value):
    return [accumulate((h, Ninv * pow(zeta, -j*i, modulus) * value(j, r))
                       for j in range(n) for i, h in enumerate(powers(g)))
            for r in range(modes)]


def frame(a, sign):
    """Taylor coefficients in v=(w-a)/a through degree modes-1."""
    ra = root(a, n)
    f = spectral((1, 0, 0), lambda j, r:
                 pow(ra, sign*j, modulus)*binomial(sign*j*Ninv, r))
    for b in range(n):
        # (1-zeta^(-b)*p*ra*(1+v)^(1/n))^(sign*j/n).
        # All terms with index >= e vanish.
        x = -p*ra*pow(zeta, -b, modulus)
        w = spectral((0, b, -1 % n), lambda j, r:
                     sum(binomial(sign*j*Ninv, l)*pow(x, l, modulus) *
                         binomial(l*Ninv, r) for l in range(e)))
        f = polytimes(w, f) if sign == 1 else polytimes(f, w)
    return f


def multiplication(f):
    return [[f[i-j] if i >= j else {} for j in range(modes)] for i in range(modes)]


def matrix_product(a, b):
    return [[accumulate((g, v) for l in range(modes)
                        for g, v in times(a[i][l], b[l][j]).items())
             for j in range(modes)] for i in range(modes)]


def taylor(a, b):
    c = b*pow(a, -1, modulus) % modulus
    change = [[{identity: comb(j, i) * pow(c-1, j-i, modulus) * pow(c, i, modulus)}
               if j >= i else {} for j in range(modes)] for i in range(modes)]
    return matrix_product(multiplication(frame(b, 1)),
                          matrix_product(change, multiplication(frame(a, -1))))


def check_cloud(gate):
    # Coordinates in order hub, cold label and mode, middle label, hot quotient.
    # Directly form both finite tensors including all entries of all group terms.
    hub, cloud = defaultdict(int), defaultdict(int)
    supp = set()
    for i in range(modes):
        for j in range(modes):
            for g, coeff in gate[i][j].items():
                supp.add(g)
                h = inverse(g)
                for x in labels:
                    target = operate(g, x)
                    hub[(target, i), (x, j), x, x[:2]] += coeff
                    source = operate(h, x)
                    hot = operate(h, x[:2]+(0,))[:2]
                    cloud[(x, i), (source, j), source, hot] += coeff
    assert hub == cloud
    assert len(supp) > 1
    # The last coordinate on its own need not be respected.
    assert any(operate(g, x)[2] != 0 for g in supp for x in labels if x[2] == 0)
    return len(supp), len(hub)


if __name__ == '__main__':
    for g in labels:
        for x in labels:
            assert operate(inverse(g), operate(g, x)) == x
    for a in (1, 2):
        assert polytimes(frame(a, 1), frame(a, -1)) == [one]+[{}]*(modes-1)
    forward, reverse = taylor(2, 1), taylor(1, 2)
    ident_matrix = multiplication([one]+[{}]*(modes-1))
    assert matrix_product(forward, reverse) == ident_matrix
    assert matrix_product(reverse, forward) == ident_matrix
    print(f"p={p}, precision {e}, {modes} modes, {len(labels)} labels. Frames and both inverses passed.")
    print("Permutations and matching tensor entries (forward, reverse):",
          check_cloud(forward), check_cloud(reverse))
