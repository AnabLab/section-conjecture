"""Checks for the elementary parts of the one-step scalar transport.

The three tests concern finite frames on individual eigenlines, correction
jets at the two centers, and prefix sums of subgroups over small 2-rings.
No claim about local tensor metric limits is made here.
"""
from math import comb
from itertools import product
from fractions import Fraction


def test_frames():
    count = defects = total = 0
    for width in (1, 2, 3, 4, 5, 6):
        m = 2**width
        for r, ell, (z, a, y), c in product(
                range(1, 9), (1, 2, 5), ((2, -3, 7), (11, 1, 4)), (1, -7)):
            mat, family = [], []
            for b in range(m):
                row = [c*(-1)**(r-i)*comb(r,i)*
                       (z + ell*(a*i+y*(r-i))-b)**(r-1) for i in range(r+1)]
                assert sum(row) == 0
                vals = [0]
                for term in row:
                    vals.append((vals[-1]+term) % m)
                assert vals[-1] == 0
                expo = [p-q for p,q in zip(vals[1:], vals)]
                assert all((v-u) % m == 0 for v,u in zip(row, expo))
                assert sum(expo) == 0
                # This is the residual integer exponent of the naive frame.
                residual = sum(v % m for v in row)
                assert residual % m == 0
                defects += bool(residual)
                total += 1
                mat.append(vals)
                family.append(expo)
            for matrix in (mat, family):
                for v in zip(*matrix):
                    for step in range(r):
                        v = [(v[(j+1) % m] - v[j]) % m for j in range(m)]
                    assert not any(v)
            count += 1
    assert defects > total//3
    print(f"{count} cyclic families, {total} sheets. "
          f"Residual powers for uncorrected frames on {defects} sheets.")


def mul(f,g,n):
    c = [0]*(n+1)
    for j,a in enumerate(f):
        for i,b in enumerate(g[:n+1-j]):
            c[i+j] += a*b
    return c


def jets():
    # Specialization f(t) = (t-theta)^(2R) u(t).
    # Truncate in t, take all y-jets of order < R at theta.
    count = 0
    for r,theta in product(range(1,9),(2,3,5)):
        n = 4*r+7
        u = [(-1)**i*(i+1) for i in range(n+1)]
        def minus_theta(h):
            return [comb(h,i)*(-theta)**(h-i) for i in range(h+1)]
        target = mul(u,minus_theta(2*r),n)
        for d in range(r):
            b = [0]*(n+1)
            for j in range(d+1):
                # Coefficient of (y-theta)^j of the truncated quotient sum.
                q = mul(minus_theta(r-j), u, n)
                assert q == mul(target,
                    [Fraction(comb(r+j+i-1,i), (-theta)**(r+j)*theta**i)
                     for i in range(n+1)],n)
                fac = (-1)**(d-j)*comb(r,d-j)*comb(r+j-1,j)
                v = mul(q, minus_theta(r-d+j), n)
                b = [aa+fac*bb for aa,bb in zip(b,v)]
            assert b == (target if d==0 else [0]*(n+1))
            count += 1
    print(count, "independent auxiliary jets and exact truncation identities")


def subgroups():
    # Work on independent variables and the paired X,N block.
    ncases = elems = 0
    for levels in ((0,1),(0,2),(0,1,2),(0,1,2,3),(0,1,2,3,4)):
        m = 2**levels[-1]
        for cols,ratio in product(('XN','c','h','I','O','T','K','cI'),(1,2)):
            width = len(cols)
            if width*(len(levels)+1)*(levels[-1]+ratio-1) > 22:
                continue
            mod = m*ratio
            def admissible(x, free, mask=0, pair=False):
                for key, v in zip(cols,x):
                    if key=='N' and pair:
                        if (x[0]+v)%m:
                            return False
                    elif key == 'K':
                        continue
                    elif key not in free:
                        if v%m:
                            return False
                    elif key in 'ch' and v%(1<<mask):
                        return False
                return True
            def group(free,mask=0,pair=False):
                return {v for v in product(range(mod),repeat=width)
                        if admissible(v,free,mask,pair)}
            blocks = [group('hXI',pair=True)]
            expect = []
            for j in reversed(range(len(levels)-1)):
                h = group('chI',levels[j])
                blocks.append(h)
                expect.append({x for x in h if 'c' not in cols or
                               x[cols.index('c')]%(1<<levels[j+1])==0})
            blocks += [group('cTN'),group('XTO')]
            expect.extend((group('c'),group('XT'),group(cols)))
            zero = (0,)*width
            previous = {zero}
            prodsize, gradesize = 1,1
            for i,block in enumerate(blocks):
                prodsize *= len(block)
                if i:
                    term = previous & block
                    assert term == expect[i-1]
                    gradesize *= len(term)
                previous = {tuple((a+b)%mod for a,b in zip(u,v))
                               for u,v in product(previous,block)}
            assert previous == expect[-1]
            assert prodsize == gradesize*len(previous)
            elems += prodsize
            ncases += 1
    print(ncases,"prefix subgroup checks, product orders summing to",elems)


if __name__ == '__main__':
    test_frames()
    jets()
    subgroups()
