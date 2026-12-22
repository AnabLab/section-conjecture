"""Finite linear algebra underlying the rank formula.

No p-adic transcendence assertion is tested. Run with Python 3.10+.
"""
from itertools import product
from random import Random


def rank(rows, p):
    basis = {}
    for row in rows:
        v = row.copy()
        for i in sorted(basis):
            v = [(a-v[i]*b) % p for a,b in zip(v,basis[i])]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            u = pow(v[j],-1,p)
            basis[j] = [(u*x) % p for x in v]
    return len(basis)


def module_rank(e,m,t,p,seed):
    # Over one matrix factor take t generic e-by-m matrices.
    rng = Random(seed)
    vectors = [[rng.randrange(p) for _ in range(m)] for _ in range(t*e)]
    rows = [[0]*(i*m)+v+[0]*((e-i-1)*m)
            for v in vectors for i in range(e)]
    result = rank(rows,p)
    assert result == e*rank(vectors,p)
    return result


def check():
    p = 1009
    n = 0
    for e,m,t in product(range(1,5), range(11), range(6)):
        assert max(module_rank(e,m,t,p,s) for s in range(2)) == e*min(m,e*t)
        n += 1
    print(f"Matrix rank identities checked in {n} dimension combinations.")
    n = 0
    for gaps in product(range(-4,5),repeat=4):
        b = [1,2,1,3]
        optimum = max(sum(u*v for u,v in zip(x,gaps))
                      for x in product(*(range(1+i) for i in b)))
        assert optimum == sum(i*max(0,j) for i,j in zip(b,gaps))
        n += 1
    print(f"Maximum gap checked for {n} lists of simple-factor gaps.")


if __name__ == "__main__":
    check()

