"""Finite dual certificates for the coefficient test in Section 8.

No libraries beyond the Python standard library.  A coefficient in the
low box is a binomial function of a point mass.  Write its restrictions
as integral sums of functions factoring through the tested quotients.
Check all entries, including the wrap between the end and the start.
"""
from math import comb


def certify_y(p, m, b):
    mod = p**m
    order = p**b
    short = p**(b-m)
    assert b > 2*m
    checked = 0
    for k in range(p**(b-2*m)):
        target = [comb(i,k) % mod for i in range(order)]
        certificate = [0]*order
        # Pointwise periodicity makes the dual calculation a disjoint
        # sum over the short residues.  Define one martingale for 1.
        # We need vectors z_j on C_{p^j}, j=0,...,m, with z_m=1,
        # z_0=0 mod p^m and sum of each group of children = p z_parent.
        # At j=m-1, each choice is fixed only mod p^(m-1).  Solve
        # upwards from z_0=0, with z_j=1 mod p^j.
        z = [0]
        for j in range(1,m+1):
            t = len(z)
            z_next = [1]*(p*t)
            for a, parent in enumerate(z):
                z_next[a] = (1 + p*(parent-1)) % mod
                assert (z_next[a]-1) % (p**j) == 0
                assert (sum(z_next[a::t]) - p*parent) % mod == 0
            term = [(z_next[i] - z[i%t]) % mod for i in range(p*t)]
            # These are exactly the integral functionals on
            # Z_p[zeta_{p^(b-m+j)}] with the other directions fixed.
            for i in range(short*t):
                assert sum(target[i%short] * term[(i//short)+r*t]
                           for r in range(p)) % mod == 0
            for i in range(order):
                certificate[i] += target[i%short] * term[(i//short)%(p*t)]
            z = z_next
        assert [v % mod for v in certificate] == target
        checked += order
    return checked


def certify_z(p,m,n):
    mod = p**m
    order = p**n
    step = p**(n-m)
    row = [1]+[0]*(step-1)
    sums = [[0]*step for _ in range(step)]
    for i in range(order):
        idx = i % step
        sums[idx] = [(u+v) % mod for u,v in zip(sums[idx],row)]
        row = [1]+[(u+v) % mod for u,v in zip(row,row[1:])]
    assert row == [1]+[0]*(step-1)
    assert all(not any(s) for s in sums)
    return order * step


if __name__ == '__main__':
    yc = zc = 0
    for p,m,b,n in [(2,2,7,9),(3,1,4,5),(3,2,5,7),(3,3,7,10),
                    (5,2,5,7),(7,2,5,7)]:
        yc += certify_y(p,m,b)
        # The two directions are independent.  Use smaller test
        # quotients for Z to keep the exhaustive check fast.
        zc += certify_z(p,m,min(n,m+3 if p<=3 else m+2))
    print(f'Low-box identities verified on {yc} Y entries, {zc} Z entries.')

