"""Convolution of three single subgroups and a repeated flag, with raw preimages."""
from itertools import product
from math import prod

def run(names,cuts,thicken):
    n = 1 << cuts[-1]
    ar = [n*thicken if name in "ph" else (thicken if name in "kr" else n)
          for name in names]
    br = [n for name in names if name in "CXNO"]
    places = [i for i,s in enumerate(names) if s in "CXNO"]
    am,bm=len(ar),len(br)
    za,zb = (0,)*am,(0,)*bm
    A=set(product(*(range(q) for q in ar)))
    B=set(product(*(range(q) for q in br)))
    a0,b0={za},{zb}
    def add(u,v):
        return tuple((i+j)%d for i,j,d in zip(u,v,ar+br))
    def pair(a,b):
        return {x+y for x in a for y in b}
    def rotate(t):
        x=[0]*am
        for j,i in enumerate(places): x[i]=t[am+j]
        return add(t,tuple(x)+zb)
    def shear(T):
        return {rotate(t) for t in T}
    def plus(u,v):
        if len(u)>len(v): u,v=v,u
        if u<=v: return v
        # v is a subgroup. Add the cosets that have not appeared already.
        ans=v.copy()
        for x in u:
            if x not in ans: ans.update(add(x,y) for y in v)
        return ans
    def star(H,F):
        return [plus(H,F[0])]+[plus(H&u,v) for u,v in zip(F,F[1:])]+[H&F[-1]]
    def pre(s,j=0,next_j=False):
        def ok(x):
            d=dict(zip(names,x))
            if d.get("r",0): return False
            if s=="G":
                return (not d.get("p",0)%n and not d.get("C",0)
                        and not d.get("O",0)
                        and not (d.get("N",0)+d.get("X",0))%n)
            return all((v%(1<<cuts[j+int(next_j and a=="p")])==0
                        if a in "ph" else True) and
                       (a in s+"k" or v%n==0) for a,v in d.items())
        return {x for x in A if ok(x)}
    def sub(s):
        return {y for y in B if all(names[i] in s or not y[j]
                                     for j,i in enumerate(places))}
    kp=pre("")
    J=pre("phIC")
    D=[pre("phI",j,True) for j in range(len(cuts)-1)]
    F=[pair(J,B),pair(J,sub("CXO"))]
    F+=[pair(pre("phI",j),b0) for j in range(1,len(cuts)-1)]
    G=shear(pair(pre("G"),sub("CN")))
    E=pair(A,b0)
    T=shear(pair(a0,B))
    un=pair(A,B)
    S=pre("phICXN")
    top=pre("phICXNO")

    W=star(G,F)
    want=[pair(S,B),pair(J,sub("CXO")),shear(pair(D[0],sub("C")))]
    want+=[pair(d,b0) for d in D[1:]]
    assert W==want, (names,cuts,thicken,"first")
    Z=star(E,W)
    assert Z==[un,pair(S,sub("CXO")),pair(J,sub("C"))]+[pair(d,b0) for d in D]
    V=star(T,Z)
    assert V.pop()=={za+zb}
    expected=[un,pair(top,B),pair(J,sub("CX")),pair(D[0],sub("C"))]
    expected+=[pair(d,b0) for d in D[1:]]
    assert V==list(map(shear,expected))
    for F0 in (F,W,Z,V):
        assert all(y<=x for x,y in zip(F0,F0[1:]))
    assert prod(map(len,F))*len(G)*len(E)*len(T)==prod(map(len,V))
    return (len(un),sum(map(len,V)),len(kp)>1,len(top)<len(A))

stats=[]
for names in ["pC","phICk","phCr","phICkr","XNC","XNO","CXNO","pCXNO",
              "phICXNO","phICXNOr","phIkCXNOr","phICXNkr"]:
    for cuts in [(0,1),(0,1,2),(0,2,3),(0,1,2,3),(0,2,4),(0,1,3,5)]:
        for e in [1,2,4]:
            bits=(len(names.strip("kr").replace('k',''))+sum(x in 'CXNO' for x in names))*cuts[-1]
            bits+=sum(x in 'phkr' for x in names)*(e.bit_length()-1)
            if bits>14: continue
            stats.append(run(names,cuts,e))
print("Convolutions",len(stats),"max group size",max(x[0] for x in stats))
print("Output orders",sum(x[1] for x in stats),"nonzero kernels",sum(x[2] for x in stats),
      "proper presenting subgroup",sum(x[3] for x in stats))
