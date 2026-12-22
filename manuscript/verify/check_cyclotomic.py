"""A check on the changes of roots in the mixed comparison.

Calculate the finite transport and its inverse from both sets of actual
spectral projectors. Use a stationary and a moving root, two monomials
and a change of the cyclotomic generator, in the full group algebra
over Z/(73^5). No asymptotic estimates are tested.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb


p, e, n, modes = 73, 5, 4, 4
mod = p**e
Ninv = pow(n, -1, mod)
units = [1, 3]
one = (1, 0, 0, 0, 0, 0)


def T(w, q):
    return 1, w % n, q % n, 0, 0, 0


def S(chi):
    return chi % n, 0, 0, 0, 0, 0


def G(i, b):
    # G adds (i*Z_w+Z_q-b)*I to O on the wire.
    return 1, 0, 0, b % n, -i % n, n-1


def action(g, v):
    c, t, u, b, l, r = g
    z, x, y, s = v
    return z, (c*x+t*z) % n, (c*y+u*z) % n, (c*c*s+b*z+l*x+r*y) % n


@lru_cache(None)
def compose(g, h):
    c, t, u, b, l, r = g
    d, v, w, a, f, j = h
    return (c*d % n, (t+c*v) % n, (u+c*w) % n,
            (c*c*a+b+l*v+r*w) % n, (l*d+c*c*f) % n, (r*d+c*c*j) % n)


def power(g, k):
    h = one
    for _ in range(k):
        h = compose(g, h)
    return h


def root(a, primitive=False):
    x = next(t for t in range(1, p) if pow(t, n, p) == a and
             (not primitive or pow(t, n//2, p) != 1))
    for i in range(1, e):
        x = next(t for t in (x+p**i*j for j in range(p))
                 if pow(t, n, p**(i+1)) == a)
    return x


zeta = root(1, True)


def binom(c, r):
    x = 1
    for j in range(1, r+1):
        x = (c+1-j)*x*pow(j, -1, mod) % mod
    return x


def collect(terms):
    out = defaultdict(int)
    for g, a in terms:
        out[g] += a
    return {g: c % mod for g, c in out.items() if c % mod}


def bi(v, g, h):
    return {compose(g, compose(k, h)): c for k, c in v.items()}


def multiply(v, w):
    return collect((compose(g, h), a*b)
                   for g, a in v.items() for h, b in w.items())


def convolve(a, b):
    return [collect((g, c) for j in range(i+1)
                    for g, c in multiply(a[j], b[i-j]).items())
            for i in range(modes)]


def spectral(g, z, f):
    assert power(g, n) == one
    return [collect((power(g, l), Ninv*pow(z, -j*l, mod)*f(j, r))
                    for l, j in product(range(n), repeat=2))
            for r in range(modes)]


@lru_cache(None)
def frame(a, sign, v, d, chi):
    """Coefficients of germ in (w-a)/a. Monomials q*w^i, q=p^n."""
    z = pow(zeta, chi, mod)
    x = root(a)*pow(zeta, v, mod) % mod
    y = p*pow(zeta, d, mod) % mod
    ret = spectral(T(1, 0), z,
                   lambda j, r: pow(x, sign*j, mod)*binom(sign*j*Ninv, r))
    for i in (1, 2):
        for b in range(n):
            value = -pow(z, -b, mod)*pow(x, i, mod)*y % mod
            f = spectral(G(i, b), z, lambda j, r:
                         sum(binom(sign*j*Ninv, l)*pow(value, l, mod) *
                             binom(i*l*Ninv, r) for l in range(e)))
            ret = convolve(f, ret) if sign == 1 else convolve(ret, f)
    return ret


def mult(f):
    return [[f[i-j] if i >= j else {} for j in range(modes)]
            for i in range(modes)]


def matmul(a, b):
    return [[collect((g, c) for l in range(modes)
                     for g, c in multiply(a[i][l], b[l][j]).items())
             for j in range(modes)] for i in range(modes)]


def gate(a, b, v, u, d, chi):
    c = b*pow(a, -1, mod) % mod
    r = [[{one: comb(j, i)*pow(c-1, j-i, mod)*pow(c, i, mod)}
          if j >= i else {} for j in range(modes)] for i in range(modes)]
    return matmul(mult(frame(b, 1, u, d, chi)),
                  matmul(r, mult(frame(a, -1, v, d, chi))))


def change(v, d, chi):
    return compose(S(pow(chi, -1, n)), T(v, d))


def rev(v, d, chi):
    return compose(T(-v, -d), S(chi))


def changed_gate(g, source, target, d, chi):
    return [[bi(v, change(target, d, chi), rev(source, d, chi)) for v in row]
            for row in g]


def check():
    generators = [T(1, 0), T(0, 1), S(3), G(1, 0), G(2, 1)]
    for g, h in product(generators, repeat=2):
        for v in product(range(n), repeat=4):
            assert action(compose(g, h), v) == action(g, action(h, v))
    for a, sign, v, d, chi in product([1, 2], [1, -1], range(n), range(n), units):
        g = change(v, d, chi)
        h = compose(T(0, -d), S(chi))
        if sign < 0:
            g, h = compose(S(pow(chi, -1, n)), T(0, d)), rev(v, d, chi)
        assert frame(a, sign, v, d, chi) == [
            bi(x, g, h) for x in frame(a, sign, 0, 0, 1)]
    f = gate(2, 1, 0, 0, 0, 1)
    r = gate(1, 2, 0, 0, 0, 1)
    assert matmul(f, r) == matmul(r, f) == mult([{one: 1}]+[{}]*(modes-1))
    assert len(f[0][0]) > 1
    tested = 0
    for v, u, d, chi in product(range(n), range(n), range(n), units):
        assert gate(2, 1, v, u, d, chi) == changed_gate(f, v, u, d, chi)
        assert gate(1, 2, u, v, d, chi) == changed_gate(r, u, v, d, chi)
        tested += 1
    print(f"n={n} p={p} precision={e} modes={modes}. "
          f"{tested} markings, all frame and gate identities, both directions.")


if __name__ == "__main__":
    check()
