"""Finite models for divisionmean.tex. These are diagnostics, not proof checks."""
from itertools import product
from math import comb,cos,pi
from fractions import Fraction as F
from random import Random

rng = Random(164378)


def pair_add(x, y, modulus):
    return tuple((a+b) % modulus for a,b in zip(x,y))


def action(mat, x, modulus):
    return tuple(sum(a*b for a,b in zip(row,x)) % modulus for row in mat)


def sheets():
    requests = [(i,j) for i in range(5) for j in range(5-i)]
    fibers = tests = wrong_sign = 0
    for D in (2,4,8,16,32):
        for N in (2,4,8,16):
            d = N*D
            for s in range(D.bit_length()):
                S = 2**s
                matrix = ((1,rng.randrange(d)),(2*rng.randrange(d),1))
                matrix2 = ((1,2*rng.randrange(d)),(rng.randrange(d),1))
                anchor = tuple(rng.randrange(D) for _ in range(2))
                expected = {pair_add(anchor, x, D) for x in product(range(0,D,S),repeat=2)}
                got = set()
                for v in product(range(0,D,S),repeat=2):
                    vv = tuple(a + D*rng.randrange(N) for a in v)
                    center = pair_add(anchor, action(matrix,vv,D), D)
                    assert center not in got
                    got.add(center)
                    for nu in requests:
                        # At p we use a second basis, unrelated to the one at infinity.
                        sheet = tuple((D*n-z)%d for n,z in zip(nu,vv))
                        assert all(x%S==0 for x in sheet)
                        off = pair_add(action(matrix2,sheet,d), action(matrix2,vv,d), d)
                        assert all(z%D==0 for z in off)  # [N] r_v has zero offset
                        assert tuple(z//D for z in off) == action(matrix2, nu, N)
                        bad = tuple((D*n+z)%d for n,z in zip(nu,vv))
                        wrong_sign += any((x+y)%D for x,y in zip(bad,vv))
                        tests += 1
                assert got == expected
                fibers += 1
    assert wrong_sign > 0
    print(f"{fibers} translated fibers, {tests} sheet requests, {wrong_sign} wrong signs detected")


def modrank(rows, p):
    pivots = {}
    for r in rows:
        while r:
            j = min(r)
            if j not in pivots:
                inv = pow(r[j], -1, p)
                pivots[j] = {a:(b*inv)%p for a,b in r.items()}
                break
            b = r[j]
            for a,c in pivots[j].items():
                val = (r.get(a,0)-b*c)%p
                if val:
                    r[a] = val
                elif a in r:
                    del r[a]
    return len(pivots)


def jet(D, p, i):
    # A one-dimensional formal chart on G_m. Use independent q, z, y'.
    # A graph y'=q+q^2 and a pulled-back smooth equation z0=P
    # for P=(1+q)^D-1 and z0=Dz+P^2-Dq^2. Centered at zero.
    basis = [(a,b,c) for a in range(i) for b in range(i-a) for c in range(i-a-b)]
    graph = {(0,0,1):1,(1,0,0):-1,(2,0,0):-1}
    eqn = {(0,1,0):D}
    for j in range(1,i):
        eqn[(j,0,0)] = comb(2*D,j)-3*comb(D,j)-D*(j==2)
    rows = []
    for a,b,c in basis:
        for f in (graph,eqn):
            row = {(a+x,b+y,c+z):v%p for (x,y,z),v in f.items()
                   if a+b+c+x+y+z < i and v%p}
            rows.append(row)
    return len(basis)-modrank(rows,p)


def jets():
    checks = failures = 0
    for D in (2,4,8,16,32,64,1024):
        for i in range(1,8):
            for p in (3,5,7,11,17,101):
                assert jet(D,p,i)==i
                checks += 1
            failures += jet(D,2,i)>i
    assert failures==42
    print(f"{checks} smooth pulled-back jets, {failures} bad-characteristic rank drops")


def trace():
    # Fourier modes on the real period torus of an elliptic curve.
    tests = 0
    for m in range(1,10):
        for a,b in product(range(-9,10),repeat=2):
            tx,ty = rng.random(),rng.random()
            avg = sum(cos(2*pi*(a*(tx+j)+b*(ty+k))/m)
                      for j,k in product(range(m),repeat=2))/m**2
            expected = 0 if (a%m or b%m) else cos(2*pi*(a*tx+b*ty)/m)
            assert abs(avg-expected)<2e-12
            # Comparing Laplacians on the averaged mode and on the source.
            if not (a%m or b%m):
                assert (a//m)**2 + (b//m)**2 == F(a*a+b*b,m*m)
            tests += 1
    print(f"{tests} Fourier modes on division fibers")


def rates():
    checks = 0
    for gam in [F(1,j) for j in [2,3,7,100,10000]]:
        ap = gam/1600
        am = ap/2
        tau = am/10
        alpha = 1-400*ap
        for g in range(1,16):
            h = 2*g
            c = h*h+h+1
            eps = ap/(2*c)
            for c1 in (1,2,4,64,512,10**5):
                lam = min(eps/2,tau/(8*(1+c1)))
                delta = lam/16
                assert c*(eps+lam)<ap and (1+c1)*lam<tau/4
                for s,a in product((1-delta,1-delta/2),(am,ap)):
                    errors = [alpha-s+c*(eps+lam)+a+6*ap,-a,1-am/2-s,
                              a-s+6*ap,a-1,-s,1-s-2*lam]
                    assert errors[0] <= alpha-1+10*ap
                    assert max(errors)+2*(1-s) < 0
                    assert 4*ap+s>1 and s>alpha+10*ap+tau
                    checks += 1
    print(f"{checks} rational scale corners, including two-window loss")


if __name__ == '__main__':
    sheets()
    jets()
    trace()
    rates()


def divisors():
    # On E^g with the product polarization H=3 sum_i [x_i=0].
    # Numerator vanishes to order M at a nonzero torsion translate
    # in one coordinate, denominator has pole order M at the origin.
    # Take a product covering [n] and the [m]-fiber over zero.
    from math import factorial
    count = sharp = 0
    for g in range(1,8):
        for m in range(2,13):
            for n in range(1,5):
                e = n**(2*g)
                d0 = 3**(g-1)*factorial(g-1)
                M = 2*m
                D = m**(2*g)
                sum_orders = M*e*m**(2*g-2)
                bound = e*d0*m**(2*g-2)*M
                assert sum_orders <= bound
                assert F(sum_orders, M*D*e) == F(1,m*m)
                sharp += sum_orders == bound
                count += 1
    print(f"{count} divisor models, {sharp} sharp one-dimensional cases")


if __name__ == '__main__':
    divisors()
