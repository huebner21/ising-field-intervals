"""Independent exact check using odd-angle binomial coefficients.

No project imports. Supply the published 34-row CSV described in README.md.
The physical identification of those coefficients is an external input.
"""
import csv
from fractions import Fraction as Q
import hashlib
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions when checking this file.")


def odd_kernel(length, w):
    """For v = 1 - s*x return C and coefficients of F(x) in the paper."""
    n = length // 2
    assert length == 2*n+1 and 0 < w < 1
    s = 1-w*w
    # cos(Lr)/cos(r) and sin(Lr)/sin(r) from (cos r + i sin r)^L.
    cos, sin = [Q(0)]*(n+1), [Q(0)]*(n+1)
    for i in range(n+1):
        for j in range(i+1):
            t = (-1)**(i+j)*comb(i,j)*s**(n-i+j)
            cos[n-i+j] += t*comb(length,2*i)
            sin[n-i+j] += t*comb(length,2*i+1)
    assert s*sum(cos)**2 + w*w*sum(sin)**2 == 1
    c = w*w*sum(sin)/(s*sum(cos))
    assert c > 0
    a = [z+c*t for z,t in zip(cos,sin)]
    f = [Q(0)]*(length+1)
    for i, t in enumerate(a):
        for j, u in enumerate(a):
            f[i+j+1] += t*u
    f = [z/sum(a)**2 for z in f]
    assert sum(f)==1
    cost = 1/(w*sum(sin)**2)
    assert cost == w*(w*w+c*c*s)/(c*c*s)
    return cost, f


def coefficients(file):
    raw = Path(file).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == '0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5'
    rows = list(csv.reader(raw.decode('ascii').splitlines()))[1:]
    table = {(int(j),int(k)):int(b) for j,k,b in rows}
    assert len(rows)==len(table)
    assert set(table)=={(j,k) for j in range(1,35) for k in range(2*j+1)}
    return table


def example(file):
    table = coefficients(file)
    cost, f = odd_kernel(35,Q(1,30))
    assert Q('.0394227560') < cost < Q('.0394227561')
    y = Q(9,20)
    assert y > Q(4,9)  # Below the path threshold in K.
    a = [Q(1)]
    for j in range(1,35):
        a.append(2*((1-y)/4)**j * sum(table[j,k]*y**k for k in range(2*j+1)))
    assert a[1] == (1-y**3)/2
    assert all(1 >= x >= z >= 0 for x,z in zip(a,a[1:]))
    # (1-F)/(1-x) = sum f_j (1+x+...+x^(j-1)).
    scaled = sum(f[j]*sum(a[:j]) for j in range(1,36))
    u = cost*scaled
    for name,value,lower in (('direct sum',sum(a),50874163828),
                             ('U',u,5366090830),('U / C',scaled,136116582721)):
        assert lower < value*10**10 < lower+1
        print(name, 'strictly between', Q(lower,10**10),'and', Q(lower+1,10**10))
    assert scaled > Q('13.61') and scaled > Q('2.67')*sum(a)
    print('Susceptibility comparison verified at y=9/20, w=1/30')
    # For L=2 the even contact law is Bernoulli(7/16).
    # At u=7/9 it saturates the auxiliary inequality.
    even = lambda u: (9*u+7/u)/16
    assert even(Q(1,3)) == Q(3,2) and even(Q(7,9))==1 and even(Q(4,5))<1
    print('Auxiliary-field test verified below, at and above b=7/9')


if __name__ == '__main__':
    example(sys.argv[1])
