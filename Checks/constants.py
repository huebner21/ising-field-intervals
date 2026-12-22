"""Exact checks for the starting interval and susceptibility lemma.

Run python3 -I -B constants.py with Python 3.10+ and the standard library.
"""
import math
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O or -OO so the verification checks execute.")


def log_enclosure(r):
    t = (r - 1) / (r + 1)
    assert 0 < t < 1
    lo = 2 * sum(t**k / k for k in range(1, 50, 2))
    return lo, lo + 2*t**51 / (51*(1-t*t))


def gaussian_tail():
    # lambda >= min(r^2, 1/16) / (1 + (3/20)/16).
    scale = 1 + Q(3, 20)/16
    rate = 1/(3*scale*16)
    assert rate == Q(20, 969)
    # Gaussian part after multiplication by n^(3/2), using pi > 3.14.
    assert 4*(3*scale/(4*Q('3.14')))**3 < Q('.237')**2
    # n^(3/2) exp(-rate*n) decreases for n >= 1000.
    assert 1000*rate > 20 > Q(3, 2)
    assert 1000**3 < 32000**2
    assert sum(Q(1, math.factorial(k)) for k in range(5)) > Q('2.7')
    assert 2*32000 / Q('2.7')**20 < Q('.001')
    return Q('.237') + Q('.001')


def green():
    tail = gaussian_tail()
    assert tail == Q('.238')
    print('Gaussian bound for n >= 1000 verified with coefficient .238')
    # a_n counts simple walks of length 2n returning to the origin
    num = 0
    for n in range(1001):
        u, s = 1, 1
        for k in range(n):
            u, rem = divmod(2*(2*k+1)*(n-k)**2*u,(k+1)**3)
            assert rem == 0
            s += u
        an = math.comb(2*n,n)*s
        if n < 5:
            assert an == [1,6,90,1860,44730][n]
        num = 36*num + an
    partial = Q(num,6*36**1000)
    assert partial < Q('0.2502728337')
    rem = Q('0.2528') - Q('0.2502728337')
    assert rem > 0 and 9000*rem**2 > tail**2
    print('Green partial x 10^10, floor', (10**10*partial)//1)
    print('Green full integral < .2528')
    assert Q('0.2528') < log_enclosure(Q(11,4))[0]/4
    assert log_enclosure(Q(11,4))[1]/4 < Q('0.253')
    assert log_enclosure(Q(9,4))[0]/4 > Q(1,5)
    assert log_enclosure(Q(11,9))[1]/4 < Q('.053')


def comparison():
    assert 64*5 < 9*Q('3.14')**4*Q('0.61')**2
    assert Q(1,4)-Q(7,22)**2 < Q(3,20)
    assert Q(23,30)<Q(5,6)
    print("Cubic dispersion and susceptibility constants verified")


if __name__ == '__main__':
    green()
    comparison()
