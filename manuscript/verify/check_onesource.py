"""Two unequal slots. The second has no period, kernel or equations."""
from itertools import product


def run(wire,cuts,ratio):
    n = 1<<cuts[-1]
    ms = [n*ratio if name in 'chk' else n for name in wire]
    small = [i for i,name in enumerate(wire) if name in 'CXNO']
    sh = [wire[i] for i in small]
    a,b = len(wire),len(small)
    z,zs = (0,)*a,(0,)*b
    def add(x,y):
        return tuple((u+v)%m for u,v,m in zip(x,y,ms+[n]*b))

    def shear(x):
        y = [0]*a
        for i,t in zip(small,x[a:]):
            y[i]=t
        return add(x,tuple(y)+zs)
    def R(B):
        return {shear(x) for x in B}

    def test(labels,j=0,cond=False,aux=False):
        def ok(d):
            for name,v in d.items():
                if labels=='G':
                    if name=='N':
                        if (v+d['X'])%n:
                            return False
                    elif name in 'cCO' and v%n:
                        return False
                elif name not in labels+'k' and v%n:
                    return False
                if name in 'ch' and v%(1<<cuts[j+int(name=='c' and cond)]):
                    return False
            return True
        dims,names = ([n]*b,sh) if aux else (ms,wire)
        return {x for x in product(*(range(r) for r in dims)) if ok(dict(zip(names,x)))}

    def B(labels):
        return test(labels,aux=True)
    def pair(u,w):
        return {x+y for x in u for y in w}
    def e(u):
        return pair(u,{zs})
    def mix(u,w):
        if u<=w: return w
        if w<=u: return u
        return {add(x,y) for x in u for y in w}
    def grade(u):
        j=pair({x[:a] for x in u},{x[a:] for x in u if x[:a]==z})
        assert len(j)==len(u)
        return j
    def star(U,F):
        return [mix(U,F[0])] + [mix(U&v,w) for v,w in zip(F,F[1:])] + [U&F[-1]]

    H = R(pair(test('G'),B('CN')))
    K = pair({z},B('CXO'))
    first = test('chIC')
    js = range(len(cuts)-1)
    D = [e(test('chI',j,True)) for j in js]
    F = [e(first),e(first)] + [e(test('chI',j)) for j in js if j]
    W = [grade(v) for v in star(H,F)]
    assert W==[pair(test('chICXN'),B('C')),e(first)] + D
    V = [grade(R(v)) for v in star(K,W)]
    assert V.pop()=={z+zs}
    assert V==[pair(test(wire),B('CX')),pair(first,B('C'))]+D
    assert all(R(v)==v for v in V)


num = 0
for cuts in [(0,1),(0,1,2),(0,2,3),(0,1,2,3),(0,2,4)]:
    for wire in ['cC','hC','cIC','ckC','XN','XNO','CXN','cCXNO','chICXNO','chIkCXNO']:
        for ratio in [1,2]:
            if (1<<cuts[-1])**len(wire)*ratio**sum(i in 'chk' for i in wire)>300:
                continue
            run(wire,cuts,ratio)
            num+=1
print(num,'unequal-slot flag calculations')

# Test the coefficient identities with unknown lengths interpreted by
# independent exact rationals, including kernel and output terms.
from fractions import Fraction
from itertools import product
from math import comb

count=0
for h,r,d,a in product(range(1,8),range(2,13),range(1,12),(1,2,5,9)):
    if d>=r:
        continue
    eta=Fraction(a,10)
    w=2*eta
    q=comb(h+d,h)
    L=70+r
    LX=131+h
    LI=153+d
    LO=22+a
    B0=Fraction(5+r,a)
    J=q*L-eta*Fraction(q*h*d,h+1)
    ed=2*(1-eta)*d
    xs=[comb(h+1+i,i-1) for i in range(1,r+1)]
    All=B0+J+LI+2*LX+L+LO
    CX=L+LX-w*sum(x+j for j,x in enumerate(xs))
    C=L-w*r
    G=B0+J-L-ed+LI+LX-w*sum(x-1 for x in xs)
    CN=L+LX-w*(r*(r+1)//2)
    CXO=L+LX+LO
    assert All+CX+C-G-CN-CXO==2*L+ed-w*r
    extra=B0+2*L-w*r
    assert extra-(B0+L-w*r)==L
    count+=1
print(count,'exact paired length calculations')
