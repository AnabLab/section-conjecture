"""Finite power-of-two tests for the two convolution and grading identities.

The full pair of slots is enumerated in both passes.  Includes different
digit cut sequences, nonsplit preimages, extra kernel and the last
operator applied independently in each slot.
"""
from itertools import product


def check(wire, cuts, extra):
    n = 2**cuts[-1]
    m = n * extra
    a = len(wire)
    zero = a*(0,)
    points = list(product(range(m),repeat=a))

    def add(x,y):
        return tuple((u+v)%m for u,v in zip(x,y))

    def shear(pt):
        return add(pt[:a],pt[a:])+pt[a:]

    def sumgroups(B,C):
        if B<=C:
            return C
        if C<=B:
            return B
        return {add(x,y) for x in B for y in C}

    def test(free, j=0, const=False):
        def good(pt):
            d = dict(zip(wire,pt))
            for name,x in d.items():
                if free=='G':
                    if name=='N':
                        if (x+d['X'])%n:
                            return False
                    elif name in 'cO' and x%n:
                        return False
                elif name not in free+'k' and x%n:
                    return False
                if name in 'ch' and x%(1<<cuts[j+int(const and name=='c')]):
                    return False
            return True
        return {p for p in points if good(p)}

    def pair(B,C):
        return {x+y for x in B for y in C}

    def first(B):
        return pair(B,{zero})

    def change(B):
        return {shear(x) for x in B}

    def grade(B):
        C = {x[:a] for x in B}
        D = {x[a:] for x in B if x[:a]==zero}
        assert len(C)*len(D)==len(B)
        return pair(C,D)

    def star(H,F):
        # Convolution of a one-term flag with an arbitrary flag.
        top = sumgroups(H,F[0])
        out = [top]+[sumgroups(H & U,V) for U,V in zip(F,F[1:])] + [H & F[-1]]
        assert all(K <= J for J,K in zip(out,out[1:]))
        return out

    H = change(pair(test('G'), test('cN')))
    K = pair({zero},test('cXO'))
    js = range(len(cuts)-1)
    U = [test('chI',j) for j in js]
    D = [first(test('chI',j,True)) for j in js]
    F = [first(U[0])]+[first(u) for u in U]
    B = [grade(t) for t in star(H,F)]
    assert B == [pair(test('chXIN'),test('c')),first(U[0])] + D
    V = [grade(change(t)) for t in star(K,B)]
    assert V.pop()=={zero+zero}  # trailing zero after disjoint slots
    assert V == [pair(test(wire),test('cX')),pair(U[0],test('c'))] + D
    assert all(change(t)==t for t in V)

    def last(p,h):
        d = dict(zip(wire,p))
        if 'O' in d:
            d['O'] = (3*d['O']+h*d.get('N',0))%m
        return tuple(d[name] for name in wire)
    for J in [K]+F+V:
        # The two independent operations do not have to agree.
        assert {last(x[:a],1)+last(x[a:],2) for x in J}==J

    # Without the repeated term the first digit loss can disappear.
    bogus = [grade(t) for t in star(H,F[1:])]
    got = [grade(change(t)) for t in star(K,bogus)]
    assert got.pop()=={zero+zero}
    return got != V[:1]+D


if __name__=='__main__':
    cnt = fail = 0
    for cuts in [(0,1),(0,2),(0,1,2),(0,2,3),(0,1,2,3),(0,1,3,4)]:
        for wire in ['c','I','k','ch','cI','hI','ck','XN','XNO','cXN','cXNO','chXINO','chXINOk']:
            for extra in [1,2]:
                size = (extra<<cuts[-1])**len(wire)
                if size>150:
                    continue
                fail += check(wire,cuts,extra)
                cnt+=1
    assert fail>0
    print(cnt,'two-slot flag systems,',fail,'changes on removing the repeated term')

