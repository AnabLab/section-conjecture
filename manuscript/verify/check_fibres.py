"""Check the full-fibre jet bound and its sharpness on cyclic covers of G_m.
The arithmetic here is only an exact example. The estimate in the paper is over Qbar.
"""
from math import comb
from random import Random

random_source = Random(14721)


def binomial_row(a, n, p):
    values = [1]
    for j in range(n):
        values.append(values[-1]*(a-j)*pow(j+1,-1,p)%p)
    return values


def solve(matrix, rhs, p):
    """Return the unique solution of a consistent full column rank linear system."""
    k = len(matrix[0])
    m = [r + [a] for r,a in zip(matrix,rhs)]
    for j in range(k):
        i = next(i for i in range(j,len(m)) if m[i][j])
        m[i],m[j] = m[j],m[i]
        inverse = pow(m[j][j],-1,p)
        m[j] = [a*inverse%p for a in m[j]]
        for i in range(len(m)):
            if i!=j:
                m[i] = [(a-m[i][j]*b)%p for a,b in zip(m[i],m[j])]
    assert all(not any(row) for row in m[k:])
    return [m[i][-1] for i in range(k)]


def check_fibres(p,D,M):
    # y^D=x. Use the common parameter x=1+w on every branch at x=1.
    # A divisor bound M*pi^*([0]+[infinity]) allows -MD through MD.
    roots = [i for i in range(1,p) if pow(i,D,p)==1]
    assert len(roots)==D
    J = range(-M*D,M*D+1)
    n = 2*M
    inverse = pow(D,-1,p)
    jets = {j: binomial_row(j*inverse,n,p) for j in J}
    def expand(f):
        return {z:[sum(f.get(j,0)*pow(z,j,p)*jets[j][i] for j in J)%p
                   for i in range(n+1)] for z in roots}
    f = {j:random_source.randrange(p) for j in J}
    table = expand(f)
    # Recover the Laurent coefficients from all D branches using characters.
    recovered = {}
    for r in range(D):
        indices = [j for j in J if j%D==r]
        rhs = [inverse*sum(pow(z,-r,p)*table[z][i] for z in roots)%p
               for i in range(n+1)]
        block = [[jets[j][i] for j in indices] for i in range(n+1)]
        recovered.update(zip(indices,solve(block,rhs,p)))
    assert recovered == f
    # y^(-MD) (y^D-1)^(2M) vanishes through degree 2M-1 at every lift.
    tight = {(i-M)*D: (-1)**(n-i)*comb(n,i) for i in range(n+1)}
    assert all(jet==[0]*n+[1] for jet in expand(tight).values())
    # (y-1)^D instead loses D orders at just one lift.
    concentrated = {i: (-1)**(D-i)*comb(D,i) for i in range(D+1)}
    assert sum(jet[0]==0 for jet in expand(concentrated).values()) == 1
    return len(J)


for p, degrees in [(193,(2,3,4,6,8,12,16,24,32,48,64,96)),(257,(2,4,8,16,32,64,128))]:
    tests = [check_fibres(p,D,M) for D in degrees for M in (1,2,3,5)]
    print("p =",p,"cyclic covers and pole bounds",len(tests),
          "coefficients recovered",sum(tests),"largest cover",max(degrees))
