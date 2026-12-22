"""Check the graph in the joint finite frame calculation in two blocks."""
from itertools import product
from check_integral import (
    taylor, identity, one, multiplication, matrix_product, modes,
    n, modulus, labels, operate, inverse, zeta, Ninv, powers
)


def add(x,y):
    return tuple((u+v)%n for u,v in zip(x,y))


def act(g,x,y):
    return operate(g,x), operate(g,y)


def check():
    operations=(taylor(2,1),taylor(1,2))
    assert matrix_product(*operations)==multiplication([one]+[{}]*(modes-1))
    checks=bad=0
    for op in operations:
        supp={g for row in op for w in row for g in w}
        for g in supp:
            for x,y in product(labels,repeat=2):
                X,Y=act(g,x,y)
                assert add(X,Y)==operate(g,add(x,y))
                assert act(inverse(g),X,Y)==(x,y)
                checks+=1
        for g,h in product(supp,repeat=2):
            violated=any(operate(g,x)!=operate(h,x) for x in labels)
            assert violated==(g!=h)
            bad+=violated
    print("Diagonal action on graph quotients",checks,"asynchronous failures",bad)
    # The diagonal spectral projector has an arithmetic identity with the
    # separate ones. Indices in the sum are modulo n.
    terms=0
    for j,r,s in product(range(n),repeat=3):
        lhs=pow(zeta,-j*r,modulus)*Ninv if r==s else 0
        rhs=sum(pow(zeta,-u*r-(j-u)*s,modulus)*Ninv**2 for u in range(n))
        assert (lhs-rhs)%modulus==0
        terms+=1
    print("Coefficients of diagonal projectors",terms)
    # The nilpotent groups have the same exponents on the two summands.
    for g in [(1,0,0),(0,1,3)]:
        for i in range(n):
            gi=powers(g)[i]
            for x in labels:
                for y in labels:
                    assert add(operate(gi,x),operate(gi,y))==operate(gi,add(x,y))
    # Replacing the second block by the identity really loses the graph action.
    assert any(operate(g,x)!=x for x in labels for g in supp)
if __name__=="__main__":
    check()
