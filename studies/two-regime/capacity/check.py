"""Exact finite controls for reflection, endpoint margins and label budgets."""
from fractions import Fraction
from itertools import product
from math import isqrt


def budget(d):
    # ceil(sqrt(2**d))
    k = isqrt(2**d)
    return k + (k*k < 2**d)


def test():
    reflections = 0
    pair_checks = 0
    for m in range(1, 40, 2):
        n = (m-1)//2
        for a in range(m):
            def code(t):
                return min((t-a)%m, (a-t)%m)
            assert set(map(code, range(m))) == set(range(n+1))
            for x,z in product(range(m),repeat=2):
                assert (code(x)==code(z)) == (x==z or (x+z-2*a)%m==0)
                reflections += 1
        h = lambda x: x*x if x <= n else -1
        for x,z in product(range(n+1),repeat=2):
            y = ((x+z)*(n+1))%m
            assert (2*y-x-z)%m == 0
            assert (h(x)+h(z)-2*h(y)>0) == (x!=z)
            pair_checks += 1
    # Extending the sharp example with the unmodified square fails.
    for m in [3,5,7]:
        n = (m-1)//2
        x,z=0,1
        y=(n+1)
        assert y>n and (x+z-2*y)%m==0 and 2*y*y>x*x+z*z
    print("Reflection triples:",reflections)
    print("One-dimensional sharpness checks:",pair_checks)
    print("Off-support counterchecks: 3")
    print("d | labels for target rate | labels to exceed Lewis rate")
    for d in (2,4,5,8,16,32,64,128):
        q=budget(d)
        assert (q-1)**2 < 2**d <= q*q
        r=(2*Fraction(58051852769,10**11))**d
        b=r.numerator//r.denominator+1
        assert b-1 <= r < b
        print(d,q,b,sep=' | ')


if __name__=='__main__':
    test()
