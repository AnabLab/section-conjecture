"""Finite tests for Comparing subcovers on one fibre, and Section 16.

The coset calculation uses the 64 triples in the text, and subgroups
containing the stabilizer. The distance check uses weighted vector-space
flags. No computation of an analytic tensor functional is involved.
"""
from itertools import product
from random import Random


def fm(a,b):
    # F_4 with X^2 + X + 1 = 0.
    return (a if b & 1 else 0) ^ ((a << 1 ^ (7 if a & 2 else 0))
                                  if b & 2 else 0)


def mul(u,v):
    x,y,z = u
    X,Y,Z = v
    return x^X, y^Y, z^Z^fm(x,Y)


def inv(u):
    x,y,z = u
    return x,y,z^fm(x,y)


def act(a,u):
    x,y,z = u
    return fm(a,x),fm(a,y),fm(fm(a,a),z)


zero = (0,0,0)
P = frozenset(product(range(4), repeat=3))


def span(a,b):
    return frozenset(mul(x,y) for x in a for y in b)


def check_group():
    for a in (1,2,3):
        assert {act(a,x) for x in P} == P
        for x,y in product(P, repeat=2):
            assert act(a,mul(x,y)) == mul(act(a,x),act(a,y))
    assert all(mul(x,inv(x)) == mul(inv(x),x) == zero for x in P)
    assert all(mul(mul(x,y),z) == mul(x,mul(y,z))
               for x,y,z in product(P, repeat=3))
    assert any(act(2,x) != x for x in P)
    assert any(mul(x,y) != mul(y,x) for x,y in product(P, repeat=2))


def subgroups():
    # A subgroup containing D corresponds to a D-stable subgroup of P.
    start = frozenset([zero])
    found = {start}
    queue = [start]
    while queue:
        H = queue.pop()
        for x in sorted(P-H):
            if x != min(act(a,x) for a in (1,2,3)):
                continue
            A = H | frozenset(act(a,x) for a in (1,2,3))
            while True:
                new = span(A,A)
                if new == A:
                    break
                A = new
            if A not in found:
                found.add(A)
                queue.append(A)
    return found


def coset(g,H):
    return frozenset(mul(g,x) for x in H)


def check_cosets():
    chain = [P, frozenset(x for x in P if x[1]==0),
             frozenset(x for x in P if x[:2]==(0,0)), frozenset([zero])]
    sections = [[(0,y,0) for y in range(4)],
                [(x,0,0) for x in range(4)],[(0,0,z) for z in range(4)]]
    all_H = subgroups()
    count = pairs = 0
    for H in all_H:
        tower = [span(L,H) for L in chain]
        if any(F != span(H,L) for L,F in zip(chain,tower)):
            continue
        count += 1
        prefixes = [zero]
        for i,sec in enumerate(sections):
            group = chain[i] & tower[i+1]
            assert group == span(chain[i+1], H & chain[i])
            dim = len(tower[i]) // len(tower[i+1])
            for x in prefixes:
                maps = {(coset(a,group),coset(mul(x,a),tower[i+1]))
                        for a in sec}
                assert len(maps) == dim
                assert len({u for u,v in maps}) == len({v for u,v in maps}) == dim
            prefixes = [mul(x,a) for x in prefixes for a in sec]
        assert set(prefixes) == P
        for K in all_H:
            if len(H)*len(K) != len(P)*len(H & K):
                continue
            assert len({(coset(x,H),coset(x,K)) for x in P}) == len(P)//len(H & K)
            pairs += 1
    H = frozenset((0,b,0) for b in range(4))
    assert H in all_H
    for g in P:
        x,y,z = g
        assert coset(g,H)==frozenset((x,b,z^fm(x,y)^fm(x,b)) for b in range(4))
    assert any(coset(g,H)!=frozenset(mul(u,g) for u in H) for g in P)
    print("Stabilizer overgroups",len(all_H),"permutable along tower",count,
          "independent ordered pairs tested",pairs)


def rank(cols):
    piv = {}
    for a in cols:
        while a:
            p = a.bit_length()
            if p not in piv:
                piv[p] = a
                break
            a ^= piv[p]
    return len(piv)


def graded(cols,n):
    # In increasing order of coordinates, use the last set bit as pivot.
    piv = {}
    for a in cols:
        while a:
            p = a.bit_length()-1
            if p not in piv:
                piv[p] = a
                break
            a ^= piv[p]
    return [1 << j for j in sorted(piv)]


def inner(z,y,n):
    # z and y are lists of (weight, vector), decreasing in weight.
    # Compute the inner product from the relative position permutation.
    result = 0
    prev = [0]*(n+1)
    Z = []
    for i,(t,u) in enumerate(z,1):
        Z.append(u)
        row = [0]
        Y = []
        for j,(s,v) in enumerate(y,1):
            Y.append(v)
            row.append(i+j-rank(Z+Y))
            entry = row[j]-prev[j]-row[j-1]+prev[j-1]
            assert entry in (0,1)
            result += t*s*entry
        prev = row
    return result


def flags():
    rng = Random(50742)
    strict_first = strict_second = tests = 0
    for n in range(2,9):
        std = [1 << j for j in range(n)]
        for example_id in range(80):
            def basis():
                values = []
                while len(values)<n:
                    x = rng.randrange(1,2**n)
                    if rank(values+[x])>len(values):
                        values.append(x)
                return values
            t = 3
            a = [n-1-(1+example_id%2)*j for j in range(n)]
            p = basis()
            E = p[:rng.randrange(n+1)]
            q = rng.randrange(len(E)+1)
            H,K,D = E[:q],E[q:],graded(E,n)
            z = sorted(zip((rng.randrange(-13,14) for _ in range(n)),basis()),
                       reverse=True)
            def val(weighted):
                # baseline temperature subtracted in both flags
                return sum(v*v for v,x in z) - 2*inner(z,weighted,n)
            def reading(L,T):
                extra = []
                for x in std:
                    if rank(L+extra+[x])>len(L)+len(extra):
                        extra.append(x)
                return val([(T,x) for x in L]+[(0,x) for x in extra])
            up = val(sorted(zip([2*t*j for j in a],std),reverse=True))
            down = val(sorted(zip([-2*t*j for j in a],std),reverse=True))
            mid = val(sorted([(t*(a[i]+int(x in D)),x)
                              for i,x in enumerate(std)],reverse=True))
            assert 2*mid <= reading(E,2*t)+up
            assert 3*reading(D,2*t//3) <= 2*mid+down
            assert 2*reading(E,2*t) <= reading(H,4*t)+reading(K,4*t)
            assert 2*reading(D,t) <= 2*(reading(H,t)+reading(K,t))+up+down
            strict_first += int(2*mid < reading(E,2*t)+up)
            strict_second += int(3*reading(D,2*t//3) < 2*mid+down)
            tests += 1
    print("Weighted flags",tests,"strict convexity inequalities at the two steps",
          strict_first,strict_second)
    assert strict_first>0 and strict_second>0


if __name__ == "__main__":
    check_group()
    check_cosets()
    flags()
