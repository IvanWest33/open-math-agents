"""Exact comparisons for the iterative identity and the independent-degree congruence."""
from functools import cache
from fractions import Fraction
from math import comb

def seed(k):
    return comb(3*k,k)*comb(2*k,k)**2

def coefficient(a, degree, exponent):
    c = [1]
    for j in range(1,degree+1):
        num = exponent * sum(a[k]*c[j-k] for k in range(1,j+1))
        value, remainder = divmod(num,j)
        assert remainder == 0
        c.append(value)
    return c[-1]

limit = 2*5**3
base = [seed(k) for k in range(limit+1)]
@cache
def power(degree, exponent):
    return coefficient(base,degree,exponent)

old=base[:33]
identities=0
for i in range(1,11):
    new=[coefficient(old,k,k) for k in range(len(old))]
    for k in range(1,len(old)):
        assert i*new[k]==power(k,i*k)
        identities+=1
    old=new

cases=0
for p in [5,7,11,13,17,19,23,29,31]:
    for r in range(1,4):
        q=p**r
        for k in range(1,min(limit//q,7)+1):
            for t in sorted({1,2,3,p,2*p,p**2}):
                diff=Fraction(power(k*q,t*q)-power(k*(q//p),t*(q//p)),t)
                assert diff.denominator%p and diff.numerator%(p**(3*r))==0
                cases+=1
print(identities,'iteration equalities;',cases,'normalized coefficient congruences')
