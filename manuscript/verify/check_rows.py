"""Finite lattice checks for the two signs and common pivots in Section 22.

All calculations are over Q with Z_p as coefficient ring. The example
uses (A meet B) join C for each operand. Each leaf acts on all
frequencies and may mix the frequencies. The two last gates preserve
them. Test actual lattice volumes on both sides of the signed identity,
then change both last gates and test independence of the reduced
negative matrix. There is no numerical approximation or cloud limit.
"""
from fractions import Fraction as Fr
from random import Random

rng = Random(20261221)


def vp(a):
    if not a:
        return float('inf')
    x, y = abs(a.numerator), a.denominator
    b = 0
    while not (x % p):
        x //= p
        b += 1
    while not (y % p):
        y //= p
        b -= 1
    return b


def clean(U, m):
    # On the first m rows eliminate by column operations over Z_p.
    # The remaining columns are a basis of the lattice of solutions.
    A = [list(map(Fr, r)) for r in U]
    vol = 0
    for i in range(m):
        j = min(range(i, len(A[i])), key=lambda j: vp(A[i][j]))
        assert A[i][j] != 0
        vol -= vp(A[i][j])
        for a in A:
            a[i], a[j] = a[j], a[i]
        for j in range(i+1, len(A[i])):
            if A[i][j]:
                u = A[i][j]/A[i][i]
                assert vp(u) >= 0
                for a in A[i:]:
                    a[j] -= u*a[i]
    return vol, [r[m:] for r in A[m:]]


def volume(A):
    return clean(A, len(A))[0]


def inverse(A):
    U = [list(map(Fr, a + i)) for a, i in zip(A, ident(len(A)))]
    for i in range(len(A)):
        j = next(j for j in range(i, len(A)) if U[j][i])
        U[i], U[j] = U[j], U[i]
        U[i] = [a/U[i][i] for a in U[i]]
        for j in range(len(A)):
            if i != j and U[j][i]:
                U[j] = [x-U[j][i]*y for x, y in zip(U[j], U[i])]
    return [a[len(A):] for a in U]


def matrix(m, n, f):
    return [[f(i, j) for j in range(n)] for i in range(m)]


def ident(n):
    return matrix(n, n, lambda i, j: int(i == j))


def block(U):
    return [sum(r, []) for row in U for r in zip(*row)]


def mul(A, B):
    return [[sum(x*y for x, y in zip(a, b) if x and y)
             for b in zip(*B)] for a in A]


def scale(s, A):
    return [[s*x for x in a] for a in A]


def randgate(n):
    # Arbitrary mixing with nontrivial elementary divisors.
    A = ident(n)
    for _ in range(n*3):
        i, j = rng.sample(range(n), 2)
        c = rng.choice([-p, -2, -1, 1, 2, p])
        A[i] = [x+c*y for x, y in zip(A[i], A[j])]
    rng.shuffle(A)
    return [[p**e*x for x in a] for a, e in
            zip(A, (rng.randrange(4) for _ in range(n)))]


def last():
    B = randgate(width)
    return matrix(d, d, lambda i, j: B[i % width][j % width]
                  if i//width == j//width else 0)


def present(A, j):
    a = j*width
    return clean(A[:a+width], a)[1]


def operand():
    return [(randgate(d), p**rng.randrange(4)) for _ in range(3)]


def equations(U):
    (a,x), (b,y), (c,z) = U
    return block([[scale(x,a), scale(-y,b), Zero],
                  [scale(x,a), Zero, scale(z,c)]])


def paired(U, V, threshold, j, q, L, M, patterns):
    # E1=A-B, E2=A'-B', S1=A+C, S2=A'+C'. The two final
    # outputs include independent fills of the baseline from
    # the future and from present + future, respectively.
    def proj(at):
        return matrix(d,d, lambda a,b: int(a==b and a>=at))
    I = mul(proj((j+1)*width), L)
    J = scale(threshold, mul(proj(j*width), M))
    Q = matrix(d,d,lambda i,h: q[i%width][h%width]
               if i//width==h//width==j else 0)
    Z = Zero
    (a,x), (b,y), (c,z) = U
    (f,t), (g,u), (h,v) = V
    A,B,C = scale(x,a), scale(y,b), scale(z,c)
    F,G,H = scale(t*threshold,f), scale(u*threshold,g), scale(v*threshold,h)
    # Cycle through all scalar pivot patterns, including those
    # whose scalar matrix has nonzero off-diagonal entries.
    pivotcols = ((1,y),(4,u*threshold),
                 ((2,z),(0,x))[patterns[0]],
                 ((5,v*threshold),(3,t*threshold))[patterns[1]])
    base = [[A,scale(-1,B),Z,Z,Z,Z,Z,Z],
            [Z,Z,Z,F,scale(-1,G),Z,Z,Z],
            [mul(L,A),Z,mul(L,C),Z,Z,Z,I,Z],
            [Z,Z,Z,mul(M,F),Z,mul(M,H),Z,J]]
    out = []
    reduced = []
    for s in (0,1):
        rows = [r[:] for r in base]
        rows[2][3] = scale(s,mul(Q,rows[3][3]))
        rows[2][5] = scale(s,mul(Q,rows[3][5]))
        T = block(rows)
        out.append(volume(T))
        # Extract and unscore the original pivot columns.
        pivot = [[Fr(x,score) for offset,score in pivotcols
                  for x in r[offset*d:(offset+1)*d]] for r in T]
        R = mul(inverse(pivot),T)
        reduced.append(R)
        assert volume(R) == out[-1]-volume(pivot)
        if s==0:
            neg = R
    assert volume(reduced[1])-volume(reduced[0]) == out[1]-out[0]
    # Independently compute conditional images and their join.
    A1 = mul(L, clean(equations(U),d)[1])
    A2 = mul(M, clean(equations(V),d)[1])
    X, Y = present(A1,j), present(A2,j)
    gain = volume(block([[X, scale(threshold,mul(q,Y))]]))-volume(X)
    assert gain == out[1]-out[0] and gain >= 0
    return neg,gain


counts = [0,0]
width = 2
for p in (3, 11, 29):
    for N in (1, 2, 3, 4):
        d = width*N
        Zero = matrix(d,d,lambda i,j: 0)
        for rep in range(2):
            U,V = operand(),operand()
            for j in range(N):
                threshold = p**rng.randrange(3)
                values = [paired(U, V, threshold, j, q, last(), last(),
                                 ((j+rep)%2,(N+rep)%2))
                          for q in (ident(2),ident(2)[::-1])]
                assert values[0][0] == values[1][0]
                for _, gain in values:
                    counts[bool(gain)] += 1
assert min(counts)>0
print('Signed row identity:', sum(counts), 'cases including', counts[1],
      'strict gains and', sum(counts)//2, 'checks of the reduced negative matrix.')
