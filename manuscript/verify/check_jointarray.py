"""Exact joint-window checks for Sections 19-21 and Appendix E.

The first test uses arbitrary submodules on a joint register, represented
modulo 17^3. The second compares two changes of frame over a common
array, including several intermediate coordinate changes. The last two
examples illustrate the need for a frequency-independent invertible
postcomposition. These tests concern finite algebra, not thermal limits.
"""
from functools import lru_cache
from random import Random

rng = Random(217005)
p = 17
b = 3
m = p**b

@lru_cache(None)
def valuation(x):
    for i in range(b):
        if x % p:
            return i
        x //= p
    return b

def kill(L, width):
    """Compute projected log size and generators with this prefix zero."""
    size = 0
    for _ in range(width):
        if not L:
            break
        i = min(range(len(L)), key=lambda i: valuation(L[i][0]))
        v = valuation(L[i][0])
        if v == b:
            L = [z[1:] for z in L]
            continue
        size += b-v
        col = L[i]
        pivot = p**v
        u = pow(col[0]//pivot,-1,m)
        tail = [x*u % m for x in col[1:]]
        L = [[(x-y*(z[0]//pivot)) % m for x,y in zip(z[1:],tail)] for z in L]
        if v:
            L.append([(m//pivot)*y % m for y in tail])
        L = [z for z in L if any(z)]
    return size,L

def size(L):
    return kill(L,len(L[0]))[0] if L else 0

def equal(L,R):
    return size(L)==size(L+R)==size(R)

def windows(L,d):
    while L and L[0]:
        cols = [c[:d] for c in L if any(c[:d])]
        h,L = kill(L,d)
        assert h==size(cols)
        yield cols
    while True:
        yield []

def matmul(A,B):
    return [[sum(x*y for x,y in zip(a,c)) % m for c in zip(*B)] for a in A]

def kron(A,B):
    return [[x*y % m for x in a for y in z] for a in A for z in B]

def block(A,N):
    return kron([[int(i==j) for j in range(N)] for i in range(N)],A)

def perm(N):
    idx = rng.sample(range(N),N)
    return [[int(idx[i]==j) for j in range(N)] for i in range(N)]

def tr(A):
    return list(map(list,zip(*A)))

def action(A,L):
    return matmul(L,tr(A)) if L else []

def fourier(L,N):
    # Hensel lift an N-th root from a primitive generator modulo 17.
    w = pow(3,p**(b-1)*(p-1)//N,m)
    assert pow(w,N,m)==1 and pow(w,N//2,m)==m-1
    d = len(L[0])//N
    return [[sum(pow(w,i*j,m)*z[d*i+r] for i in range(N)) % m
             for j in range(N) for r in range(d)] for z in L]

def shear(N):
    A = [[int(i==j) for i in range(N)] for j in range(N)]
    for _ in range(2*N):
        i,j = rng.sample(range(N),2)
        a = rng.randrange(m)
        A[i]=[(x+a*y) % m for x,y in zip(A[i],A[j])]
    return A

def joint(N,d):
    L = []
    for i in range(N):
        for _ in range(rng.randint(1,d)):
            v = p**rng.randrange(b)
            L.append([0]*(i*d)+[rng.randrange(m)*v % m for _ in range(d)]+
                     [0]*((N-i-1)*d))
    return L

tested = mixed = 0
for N,t in [(2,1),(4,1),(4,2),(8,2)]:
    for trial in range(8):
        a,b0 = 2,2+trial%2
        d = a*b0
        raw = joint(N,d)
        # Actual input can couple the two kinds of coordinates.
        mixed += size(raw)<sum(size([[x for i,x in enumerate(z)
                              if i%d//b0==j] for z in raw]) for j in range(a))
        F = fourier(raw,N)
        mb,ma = perm(a),perm(a)
        charts = [perm(b0) for _ in range(4)]
        common = [shear(b0) for _ in range(3)]
        arcs = [matmul(matmul(charts[i+1],U),tr(charts[i]))
                for i,U in enumerate(common)]
        jb,ja = common[0],arcs[0]
        for V,U in zip(arcs[1:],common[1:]):
            ja,jb = matmul(V,ja),matmul(U,jb)
        U = kron(mb,jb)
        V = kron(ma,matmul(ja,charts[0]))
        C = kron(matmul(ma,tr(mb)),charts[-1])
        assert V==matmul(C,U)
        # Check both placements of all postoperations, including the reset.
        assert fourier(action(block(U,N),raw),N)==action(block(U,N),F)
        B,A = action(block(U,N),F),action(block(V,N),F)
        assert action(block(C,N),B)==A
        for _,I,Wb,Wa in zip(range(N//t),windows(F,d*t),windows(B,d*t),windows(A,d*t)):
            assert equal(action(block(U,t),I),Wb)
            assert equal(action(block(V,t),I),Wa)
            assert equal(action(block(C,t),Wb),Wa)
            tested += 1
assert mixed
# A singular postoperation can introduce a new surviving vector.
L=[[1,0,0,1]]
A=[[0,0],[0,1]]
I=windows(L,2)
J=windows(action(block(A,2),L),2)
next(I); next(J)
assert size(action(A,next(I)))==0 and size(next(J))==b
# An invertible frequency mixer need not commute with prefix conditioning.
L=[[1,0]]
assert size(next(windows(L,1)))==b
assert size(next(windows(action([[0,1],[1,0]],L),1)))==0
print(f"Joint array: {tested} windows, {mixed} coupled examples, 2 boundary cases.")

