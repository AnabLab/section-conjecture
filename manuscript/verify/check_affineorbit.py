"""Audit the finite group counts for affineorbit.tex. Python 3."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from random import Random

I, Z = (1, 0, 0, 1), (0, 0)
rng = Random(175878)


def trials(D, N, S, kind):
    n = D*N

    def plus(x, y):
        return tuple((a+b) % n for a, b in zip(x, y))

    def neg(x):
        return tuple(-a % n for a in x)

    def act(M, x):
        a, b, c, d = M
        v, w = x
        return ((a*v+b*w) % n, (c*v+d*w) % n)

    def inverse(M):
        a, b, c, d = M
        e = pow(a*d-b*c, -1, n)
        return tuple((x*e) % n for x in (d, -b, -c, a))

    def mul(g, h):
        x, M, r = g
        y, B, s = h
        e, f, i, j = B
        a, c = act(M, (e, i))
        b, d = act(M, (f, j))
        return (plus(x, act(M, y)), (a, b, c, d), r*s % n)

    def record(z, g):
        x, M, _ = g
        return act(inverse(M), plus(z, x))

    flip, shear = (0, 1, 1, 0), (1, 1, 0, 1)
    anchor = (0, 1)
    m = [flip, shear, shear, I, flip, shear][kind]
    x = plus(anchor, neg(act(m, anchor))) if kind < 2 else (1, 0)
    gens = [((S % n, 0), I, 1), ((0, S % n), I, 1), (x, m, 3 % n)]
    if kind == 2:
        gens.append((Z, I, -1 % n))
    if kind == 5:
        gens.append((Z, (1, n//2, 0, 1), 1))

    unit = (Z, I, 1)
    seen, todo = {unit}, deque([unit])
    while todo:
        g = todo.popleft()
        z = record(Z, g)
        for v in gens:
            h = mul(g, v)
            assert record(z, v) == record(Z, h)
            if h not in seen:
                seen.add(h)
                todo.append(h)

    # The quotient by matrices and generators of roots gives a model
    # of the different embeddings of the field of constants.
    cts = Counter((M, c) for _, M, c in seen)
    assert len(set(cts.values())) == 1
    e = next(iter(cts.values()))
    orbit = Counter(record(Z, g) for g in seen)
    assert len(set(orbit.values())) == 1
    assert len(orbit) <= n**2
    assert next(iter(orbit.values())) * len(orbit) == e*len(cts)
    restricted = Counter(record(Z, g) for g in seen if g[1:] == (I, 1))

    Pi = {tuple((-a) % D for a in z) for z in orbit}
    cosets = Counter(tuple(a % S for a in v) for v in Pi)
    assert set(cosets.values()) == {(D//S)**2}
    assert len(Pi)*N**2 == len(orbit)
    got = set()
    for v in Pi:
        w = tuple(a + D*rng.randrange(N) for a in v)
        for nu in product(range(N), repeat=2):
            t = tuple((D*a-b) % n for a, b in zip(nu, w))
            assert t not in got and t in orbit
            got.add(t)
            assert plus(t, w) == tuple(D*a for a in nu)
            assert all((N*(a+b)) % n == 0 for a, b in zip(t, w))
    assert got == set(orbit)

    # Tilt the masses unevenly, retaining a uniform lower bound on
    # each individual sheet. Test the three density estimates.
    masses = Counter()
    for g in seen:
        masses[record(Z, g)] += rng.randrange(1, 30)
    total, kappa = sum(masses.values()), Fraction(len(seen), sum(masses.values()))
    for z in orbit:
        cost = Fraction(total, masses[z])
        assert cost <= len(orbit)/kappa
        assert cost / len(Pi) <= N**2 / kappa
        assert cost / len(orbit) <= 1/kappa
    return (len(seen), len(orbit), len(cts), len(restricted) < len(orbit),
            1 < len(cosets) < S**2, sum(g[0] != record(Z, g) for g in seen))


def main():
    results = [trials(D, N, S, kind)
               for D, N in ((2, 2), (2, 4), (4, 2), (4, 4), (8, 2), (8, 4))
               for S in (1, 2, 4, 8) if S <= D for kind in range(6)]
    sheets, offsets, fields, strict, partial, wrong = map(sum, zip(*results))
    assert strict and partial and wrong
    print(len(results), "group models,", sheets, "sheets,", offsets, "records,", fields,
          "constant-field embeddings")
    print(strict, "models need multiple constant-field embeddings,", partial,
          "have a proper union of multiple cosets")
    print(wrong, "records detect the omission of the inverse basis change")


if __name__ == "__main__":
    main()
