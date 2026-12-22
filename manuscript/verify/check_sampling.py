"""Exact modular check for the transposed grid shift in actual.tex."""
from random import Random
rng = Random(100021)
tests = 0
for p in (13,29,61):
    m = p**5
    for d in range(1,5):
        L = 2*d+3
        for _ in range(4):
            alpha = [x+p*rng.randrange(m//p) for x in rng.sample(range(1,p),L)]
            # V is the transpose of the evaluation matrix.
            V = [[pow(a,i,m) for a in alpha] for i in range(L)]
            A = [V[i]+[int(i==j) for j in range(L)] for i in range(L)]
            for i in range(L):
                A[i] = [(t*pow(A[i][i],-1,m))%m for t in A[i]]
                for j in range(L):
                    if i!=j:
                        A[j] = [(x-A[j][i]*y)%m for x,y in zip(A[j],A[i])]
            vinv = [r[L:] for r in A]
            for l in range(-d,d+1):
                for i in range(d,L-d):
                    # Compute row i of V diag(alpha^l) V^{-1}.
                    row = [V[i][k]*pow(a,l,m)%m for k,a in enumerate(alpha)]
                    out = [sum(row[k]*vinv[k][j] for k in range(L))%m for j in range(L)]
                    assert out==[int(j==i+l) for j in range(L)]
                    tests+=1
print('Verified',tests,'interior rows, including negative powers.')
