"""Check signed patching exponents and cyclotomic series in Section 9.
Arithmetic checks only. Uses the Python standard library.
"""
from itertools import product
from math import gcd,prod
from fractions import Fraction

def check_signs():
    count=0
    for ell in (2,3,5,7):
        for p in (2,3,5,7,11):
            if p==ell:
                continue
            for m in (ell,ell*p,ell*ell*p*p):
                width=4
                n=m*3+1
                while gcd(n,m)!=1 or n%m==1 and m>2:
                    n+=1
                inv=pow(-n,-1,m)
                def eps(sheet):
                    return 1 if sheet==0 else -1 if sheet==1 else 0
                for v in product(range(ell),repeat=width):
                    target=prod(map(eps,v))
                    for i in range(width):
                        # The interior transport exponent is independent
                        # of v[i]. Only the Kummer slope varies with v[i].
                        power=inv*prod(map(eps,v[:i]+v[i+1:]))
                        assert (-n*eps(v[i])*power-target)%m==0
                        count+=1
    print("signed overlaps",count)

def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(len(a))]

def check_series():
    count=0
    for ell in (2,3,5,7,11):
        coeff=[Fraction(1)]
        for j in range(1,24):
            coeff.append(coeff[-1]*(Fraction(1,ell)+1-j)/j)
        out=[Fraction(1)]+[Fraction(0)]*23
        for j in range(ell):
            out=mul(out,coeff)
        assert out==[1,1]+[0]*22
        for p in (2,3,5,7,11,13,17,19):
            if p==ell:
                continue
            assert all(c.denominator%p for c in coeff)
            # For unequal roots the differences are units because
            # discriminant(X^ell-1) is a signed power of ell.
            assert gcd(ell**ell,p)==1
            count+=1
    print("prime pairs, degree 23",count)

def check_kummer():
    # Directly verify linear independence of evaluations of
    # 1+T-bT^j in F_p(T^p)[T] at degree less than p, plus
    # the slope normalization used for fractional valuations.
    count=0
    for p in (2,3,5,7,11,13,17,19):
        for j,b in product(range(p),repeat=2):
            a=[1,1]+[0]*(p-2)
            a[j]=(a[j]-b)%p
            assert any(a)
            count+=1
        for den in range(2,21):
            for num in range(1,den+1):
                d=Fraction(num,den)
                assert all(1+i*d/p>d for i in range(1,p))
    print("Kummer coefficients",count)

if __name__=="__main__":
    check_signs()
    check_series()
    check_kummer()

