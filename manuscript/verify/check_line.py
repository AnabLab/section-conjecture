"""Check the single-direction rank witnesses against literal group ring evaluation."""
from math import comb
from random import Random

prng = Random(1123581321)

def evaluation(A, B, m, p, d):
    # image of the m-fold translation difference in F_p[Z]/Z^d
    # (1+Z)^A [(1+Z)^B - 1]^m
    out = [0] * d
    for i in range(m+1):
        c = (-1)**(m-i) * comb(m,i) % p
        if not c:
            continue
        n = A + B*i
        entry = 1
        for j in range(min(d,n+1)):
            out[j] = (out[j]+entry*c) % p
            entry = entry*(n-j)//(j+1)
    return out

def check(p, d, data):
    f = [sum(w*comb(a,i) for w,a,b in data if b % p) % p for i in range(d)]
    if not any(f):
        return 0
    order = next(i for i, u in enumerate(f) if u)
    pj = 1
    while pj <= order:
        pj *= p
    witnesses = list(range((p-1)*pj,d-order,(p-1)*pj))
    for m in witnesses:
        y = [0]*d
        for w,a,b in data:
            q=evaluation(a,b,m,p,d)
            y = [(u+w*v)%p for u,v in zip(y,q)]
        assert y[:m+order]==[0]*(m+order) and y[m+order]==f[order]
    return len(witnesses)

if __name__=="__main__":
    count=0
    for p,n in [(3,4),(5,3),(7,2)]:
        d = p**(n-1)*(p-1)
        for _ in range(30):
            a,b,s=prng.randrange(1,8),prng.randrange(1,8),prng.randrange(8)
            if not b%p:
                b+=1
            data=[((-1)**(s-i)*comb(s,i),a+i,b+p*prng.randrange(4)) for i in range(s+1)]
            data += [(1,2,p),(-1,1,0)]
            count+=check(p,d,data)
    print(f"Checked {count} independent initial terms")
