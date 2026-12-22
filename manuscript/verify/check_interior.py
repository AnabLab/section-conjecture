"""Finite models for the window assertions of Sections 23.9 and E.

Use direct sums of full Z_17 lattices containing p^b times the origin,
represented exactly modulo p^b. Impose vanishing of the past after
Fourier transform. Test directed errors separately, including equality
cases, and the two signs in the averaging step. No analytic claim about
the arithmetic tensor functionals is tested by this calculation.
"""
from itertools import product, permutations
from random import Random
from functools import lru_cache

rng = Random(703621)
p = 17
b = 4
M = p**b


@lru_cache(None)
def order(x):
    if x == 0:
        return b
    i = 0
    while not x % p:
        i += 1
        x //= p
    return i


def constrain(columns, n):
    """Return log size of the projection and columns for the kernel."""
    a = [list(x) for x in columns]
    size = 0
    for _ in range(n):
        if not a:
            break
        i = min(range(len(a)), key=lambda j: order(a[j][0]))
        v = order(a[i][0])
        if v == b:
            a = [x[1:] for x in a]
            continue
        x = a.pop(i)
        size += b - v
        unit = pow(x[0]//p**v, -1, M)
        tail = [t*unit % M for t in x[1:]]
        # Each other generator can now be given first coordinate zero.
        a = [[(u-(y[0]//p**v)*w) % M for u, w in zip(y[1:], tail)]
             for y in a]
        # The pivot may itself have a nonzero multiple in the kernel.
        if v:
            a.append([t*p**(b-v) % M for t in tail])
        a = [x for x in a if any(x)]
    return size, a


def logsize(X):
    return constrain(X, len(X[0]))[0] if X else 0


def inclusion(X, Y):
    return logsize(X+Y) == logsize(Y)


def windows(L, width, number):
    R = L
    for _ in range(number):
        cur = [x[:width] for x in R]
        size, R = constrain(R, width)
        assert size == logsize(cur)
        yield cur
    assert not R


def directed(X, Y):
    # Calls at integer thresholds are volumes gained on adjoining p^q Y.
    # Linear interpolation gives twice the area as the integer below.
    vol = logsize(X)
    calls = []
    for q in range(b):
        scale = p**q
        calls.append(logsize(X+[[t*scale % M for t in y] for y in Y])-vol)
    calls.append(0)
    assert all(a >= z for a, z in zip(calls, calls[1:]))
    assert all(a+c >= 2*z for a, z, c in zip(calls, calls[1:], calls[2:]))
    return calls[0]+2*sum(calls[1:])


def random_lattice(d):
    vectors = []
    for j in range(d+1):
        power = p**rng.randrange(b+1)
        vectors.append([power*rng.randrange(M) % M for _ in range(d)])
    return vectors


def fourier(samples):
    n = len(samples)
    z = pow(3, (p-1)*p**(b-1)//n, M)
    assert pow(z, n, M) == 1
    assert n == 1 or pow(z, n//2, p) != 1
    return [[t*pow(z, i*j, M) % M for i in range(n) for t in x]
            for j, X in enumerate(samples) for x in X]


cases = 0
strict = 0
for N, length in ((4, 1), (8, 1), (8, 2), (16, 1), (16, 2), (16, 4)):
    P = N//length
    for trial in range(5):
        d = 1+trial % 2
        samples = [random_lattice(d) for _ in range(N)]
        X = fourier(samples)
        width = d*length
        assert logsize(X) == sum(map(logsize, samples))
        assert inclusion([x[width:]+x[:width] for x in X], X)
        W = list(windows(X, width, P))
        assert sum(map(logsize, W)) == logsize(X)
        assert all(inclusion(v, u) for u, v in zip(W, W[1:]))
        strict += sum(logsize(u) > logsize(v) for u, v in zip(W, W[1:]))
        for _ in range(2):
            T = random_lattice(width)
            first = [directed(Y, T) for Y in W]
            last = [directed(T, Y) for Y in W]
            assert first == sorted(first)
            assert last == sorted(last, reverse=True)
            dsq = [f+g for f, g in zip(first, last)]
            for i, e in enumerate(dsq):
                assert e*min(i+1, P-i) <= sum(dsq)
            for seq in (first, last):
                for a in (0, 2, 7, 14):
                    for gap in (abs, lambda x: max(0,x)):
                        errors = [gap(x-a)**2 for x in seq]
                        for i, e in enumerate(errors):
                            assert e*min(i+1, P-i) <= sum(errors)
            cases += P
assert strict > 0

sharp = 0
for P in (2, 4, 8, 16):
    for j in range(P+1):
        samples = [[[1]] if t < j else [[p]] for t in range(P)]
        rng.shuffle(samples)
        W = list(windows(fourier(samples), 1, P))
        assert list(map(logsize, W)) == [b]*j+[b-1]*(P-j)
        if j:
            u = [directed([[p]], Y) for Y in W]
            assert j*u[j-1] == sum(u) > 0
            sharp += 1
        if j < P:
            u = [directed(Y, [[1]]) for Y in W]
            assert (P-j)*u[j] == sum(u) > 0
            sharp += 1

# Signed means can hide positive deviations from matched negatives.
# Check (23.9) after multiplying through by the index set size.
pos = lambda x: max(0,x)
count = ties = 0
pairs = list(product((-1,0,1), repeat=2))
for A, B, C, E in product(pairs, repeat=4):
    for perm in permutations(range(2)):
        # A at infinity, B at infinity, C at p, E the arc targets.
        # A at p matches C via the permutation.
        lhs = sum(abs(C[perm[i]]-A[i]) for i in range(2))
        rhs = (2*sum(pos(C[perm[i]]-E[i]) for i in range(2))
               + 2*sum(abs(a-e) for a,e in zip(A,E))
               + pos(sum(A)-sum(B)) + sum(abs(y-z) for y,z in zip(B,C)))
        assert lhs <= rhs
        count += 1
        ties += lhs == rhs
print("Interior windows:", cases, "directed comparisons,", strict,
      "strict steps,", sharp, "sharp examples.")
print("Signed row inequality:", count, "tests,", ties, "equalities.")
