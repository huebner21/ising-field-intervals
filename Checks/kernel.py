"""Verify the majorant and the cubic sign bisection with rational arithmetic.

Run python3 -I -B kernel.py b_nk_n1_to_34.csv with Python 3.10+.
The SHA-256 digest below pins the file to the table cited in the paper.
The 34-row example exercises bisection separately from the small-order
shortcut. It does not generate rows or claim a sharper critical interval.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import csv
import hashlib
import sys

if not __debug__:
    raise RuntimeError("Run without -O or -OO so the verification checks execute.")


# K increases as y decreases. These are exp(-4a) and exp(-4b).
Y_A, Y_B = Q(4, 9), Q(4, 11)


def cheb(L, second=False):
    """T_L(1-2v) or U_L(1-2v)."""
    a, b = [0], [1]
    for j in range(L):
        c = [0]*(len(b)+1)
        for i, t in enumerate(b):
            k = 1 if not j and not second else 2
            c[i] += k*t
            c[i+1] -= 2*k*t
        for i,t in enumerate(a):
            c[i] -= t
        a, b = b, c
    return b


def val(p,x):
    a=0
    for z in reversed(p):
        a = a*x + z
    return a


def change(p,s):
    """Substitute v=1-s*x."""
    a=[]
    for b in reversed(p):
        a=[x-s*y for x,y in zip(a+[0],[0]+a)]
        a[0]+=b
    return a


def optimal(L, w):
    s = 1-w*w
    T, U = cheb(L), cheb(L-1,True)
    c = 2*w*w*val(U,w*w)/(1+val(T,w*w))
    assert c>0
    D = w*w+c*c*s
    H = [0]*(L+2)
    for j,x in enumerate(T):
        a=Q((j==0)+x,2)
        b=Q((j==0)-x,2)*c*c
        H[j+1]+=a-b
        H[j]+=b
    for j,x in enumerate(U):
        H[j+1]+=2*c*x
        H[j+2]-=2*c*x
    assert H[0]==0 and val(H,w*w)==D
    F = change([w*w*t/D for t in H[1:]],s)
    assert sum(F)==1
    C = w*D/(c*c*s)
    assert C==2*w/(1-val(T,w*w))
    p=[C*(1-F[0])]
    for f in F[1:-1]:
        p.append(p[-1]-C*f)
    assert p[-1]==C*F[-1] and sum(p)==1/w
    for i in range(13):
        x=Q(i,12)
        u=val(p,x)
        assert w/(1-s*x)<=u and u*(1-x)<=C
    return p,C


def residual_identity(L, c):
    # Write v = (1-t)/2.  After clearing the common linear denominator,
    # each side has degree at most L+1.  Test L+2 distinct rational nodes.
    rho = (1-c) / (1+c)
    T, U = cheb(L), cheb(L-1, True)
    for k in range(L+2):
        v = Q(k, L+1)
        t = 1 - 2*v
        h = (v*(1+val(T, v)) + c*c*(1-v)*(1-val(T, v)))/2
        h += 2*c*v*(1-v)*val(U, v)
        phase = 2*h / (v+c*c*(1-v)) - 1
        if rho == 0:
            assert phase == -val(cheb(L+1), v)
            continue
        # KVZ (2.6)-(2.7), including the signed reflection when rho > 0.
        eta, u = -abs(rho), (-t if rho > 0 else t)
        a = -(eta + 1/eta) / 2
        r = (val(cheb(L+1), (1-u)/2) / eta - 2*val(T, (1-u)/2)
             + eta*val(cheb(L-1), (1-u)/2))
        approx = (1-2*eta**L*r/(eta-1/eta)**2)/(u+a)
        error = abs(eta)**L / (a*a-1)
        sign = -1 if rho > 0 else (-1)**L
        assert phase == sign*(1/(a+u)-approx)/error


def moment_obstruction():
    """Two laws matching moments of orders 0 and 1 for L=2."""
    w = Q(1, 3)
    s = 1 - w*w
    x1 = (1-2*w*w)/(2*s)
    p, C = optimal(2, w)
    assert x1 == Q(7, 16) and C == Q(27, 32)
    # The limiting even law has masses 1-x1 and x1 at 0 and 1.
    # The odd law has unit mass at x1, so J(odd) = 1/(1-x1).
    mean_R = (1-x1)*w + x1/w
    assert mean_R == val(p, x1) == Q(3, 2)
    assert mean_R*(1-x1) == C
    # Move 1 to t<1 and recompute the weight to preserve the first moment.
    last = 0
    for k in range(1, 21):
        t = 1-Q(1, 2**k)
        weight = x1/t
        assert 0 < weight < 1 and weight*t == x1
        ratio = ((1-weight)*w + weight*w/(1-s*t))*(1-x1)
        assert last < ratio < C
        last = ratio
    print("Matching-moment example L=2, w=1/3, x1 =", x1, "limiting ratio", C)


def bisect_cubic(L, statistic):
    """Return exp(-4A), exp(-4B) for the two trial couplings A <= B.

    The callback takes rational y and returns U(-log(y)/4) as a rational.
    A collapsed endpoint uses the known starting bound on one side.
    """
    assert isinstance(L, int) and L >= 2
    q5 = Q(6, 5)**5 / L

    def compare(y):
        u = statistic(y)
        assert isinstance(u, (int, Q))
        return u**5 - q5

    ya, yb = Y_A, Y_B
    if compare(ya) >= 0:
        return ya, ya
    if compare(yb) <= 0:
        return yb, yb
    for _ in range(6 + (L-1).bit_length()):
        mid = (ya+yb)/2
        diff = compare(mid)
        if diff == 0:
            return mid, mid
        if diff < 0:
            ya = mid
        else:
            yb = mid
    assert compare(ya) < 0 < compare(yb)
    assert Q(11, 16)*(ya-yb) <= Q(1, 1152*L)
    return ya, yb


def log_pair(y, D):
    """Enclose -log(y)/4 by an atanh series of width at most 1/D."""
    assert Y_B <= y <= Y_A
    t = (1-y)/(1+y)
    term, total, n = t, Q(0), 1
    while True:
        total += term/(2*n)
        term *= t*t
        n += 2
        tail = term/(2*n*(1-t*t))
        if D*tail <= 1:
            return total, total + tail


def grid_pair(test, D):
    """test(r) is true exactly when 0 <= r <= the target, which lies in [0,1)."""
    i, j = 0, D
    assert test(Q(0)) and not test(Q(1))
    while i + 1 < j:
        m = (i+j)//2
        if test(Q(m, D)):
            i = m
        else:
            j = m
    return Q(i, D), Q(j, D)


def cubic_interval(L, statistic):
    """Outward rational endpoints given exact U(y). L is the number of moments."""
    assert isinstance(L, int) and L >= 2
    D = 10000*L
    lo = log_pair(Y_A, D)[0]
    hi = log_pair(Y_B, D)[1]
    if Q('.059')**5 * L**2 > 1:
        ya, yb = bisect_cubic(L, statistic)
        A = log_pair(ya, D)[0]
        B = log_pair(yb, D)[1]
        r = grid_pair(lambda x: (1-x*x)**5 * L**2 >= Q(6,5)**10, D)[0]
        v5 = (Q('1.3801')*Q(5,6))**5 / L**4
        v = grid_pair(lambda x: x**5 <= v5, D)[1]
        t = grid_pair(lambda x: x**10 <= v5, D)[1]
        lo = max(lo, A*r)
        hi = min(hi, B + Q(5,6)*v + Q('.61')*t)
    a, b = Q((lo*D)//1, D), Q(-((-hi*D)//1), D)
    assert a <= lo <= hi <= b
    assert (b-a)**5 * L**2 < Q('.9')**5
    return a, b


def from_moments(L, moments):
    """moments(y) supplies [1,a_1(y),...,a_{L-1}(y)] in exact arithmetic.

    The theorem presumes actual cubic Ising coefficients. This callback
    interface does not verify physical realizability. The small-order
    shortcut requires no coefficients and skips polynomial construction.
    """
    p = None

    def statistic(y):
        nonlocal p
        if p is None:
            p, _ = optimal(L, Q(7, 6*L))
        m = moments(y)
        assert len(m) == len(p) == L and m[0] == 1
        assert all(isinstance(t, (int, Q)) for t in m)
        return sum(t*b for t, b in zip(m, p))

    return cubic_interval(L, statistic)


def rounding_tests():
    # Synthetic tests of sign logic and widths only. No Ising claim for these inputs.
    for L in (2, 35, 2000, 24300001, 10**18):
        for statistic in (lambda y: Q(0), lambda y: Q(1), lambda y: 5*(Y_A-y),
                          lambda y: 10*(Y_A-y)*(1+100*(y-Q(2,5))**2)):
            cubic_interval(L, statistic)
    # First L with z < 0.059, plus its two neighbours.
    boundary = next(n for n in range(2, 2001) if Q('.059')**5*n*n > 1)
    for L in range(boundary-1, boundary+2):
        cubic_interval(L, lambda y: 5*(Y_A-y))
    print("Rational endpoint checks passed. First L in large-order branch:", boundary)


def check_bisection():
    # For L=32 the threshold is exactly 3/5. Test endpoint ties,
    # priority when both endpoints qualify, and an exact interior hit.
    q = Q(3, 5)
    mid = (Y_A+Y_B)/2
    assert bisect_cubic(32, lambda y: q) == (Y_A, Y_A)
    assert bisect_cubic(32, lambda y: q+Y_B-y) == (Y_B, Y_B)
    assert bisect_cubic(32, lambda y: q+mid-y) == (mid, mid)
    assert bisect_cubic(32, lambda y: 1) == (Y_A, Y_A)
    assert bisect_cubic(32, lambda y: 0) == (Y_B, Y_B)
    # Synthetic crossing in the large-order branch, with irrational q.
    L = 2000
    assert Q('.059')**5 * L**2 > 1
    ya, yb = bisect_cubic(L, lambda y: 5*(Y_A-y))
    assert Y_B < yb < ya < Y_A
    print("Cubic bisection verified on endpoint, equality and crossing cases")


def verify_constants():
    for L in range(2, 25):
        for c in [Q(1, 3), Q(1), Q(3)]:
            residual_identity(L, c)
    print("Exact reciprocal-error identities checked for L=2..24 and c=1/3,1,3")
    a = Q(7,6)
    lower = sum((-1)**i*a**(2*i+1)/factorial(2*i+1) for i in range(4))
    assert a/lower**2 < Q('1.3801')
    b = Q('1.3801')*Q(5,6)
    assert b < Q('1.073')**2
    z = Q('0.059')
    assert (Q('0.9')-Q('.001'))*z > Q('0.053')
    assert Q('0.95')**2 < 1-z*Q(36,25)
    coef = Q('.253')*Q(36,25)/Q('1.95')+Q('.61')*Q('1.073')+Q(5,6)*b*z
    assert coef == Q(168088103, 187200000)
    assert Q(11,16)*(Y_A-Y_B)/64 == Q(1,1152) < Q('.001')
    assert coef + Q('.001') + 2*Q('.0005') < Q('.9')
    print("Width ratio below",coef,"+ .002 < 9/10 including bisection and rounding")
    for e in [Q('.001'),Q('.000001')]:
        v = (Q('.9')/e)**5
        n = isqrt(v.numerator // v.denominator)
        assert n*n<=v<(n+1)**2
        print("Width strictly below",e,"sufficient N",n)
    for L in [*range(2,38),48,64,100]:
        p,C=optimal(L,a/L)
        assert C*L<Q('1.3801')
    print("Exact rational kernel identities checked L=2..37,48,64,100")


def rows(path):
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5'
    P=[[] for j in range(35)]
    for i,j,z in list(csv.reader(raw.decode().splitlines()))[1:]:
        assert int(j)==len(P[int(i)])
        P[int(i)].append(int(z))
    assert all(len(P[i])==2*i+1 for i in range(1,35))
    L = 35
    p, _ = optimal(L, Q(7, 6*L))

    def moments(y):
        return [1]+[2*((1-y)/4)**i*val(P[i],y) for i in range(1,35)]

    def statistic(y):
        return sum(t*b for t,b in zip(moments(y),p))

    assert Q('.059')**5 * L**2 <= 1
    print("N=34 starting interval rounded outwards:", *from_moments(L, moments))
    ya, yb = bisect_cubic(L, statistic)
    assert Y_B < yb < ya < Y_A
    print("N=34 extra bisection check, y_A =", ya, "y_B =", yb)
    for y in [Q(9,20),Q(47,100),Q(48,100),Q(49,100)]:
        u=statistic(y)
        z=(1-y)/(1+y)
        k0=sum(z**j/j for j in range(1,42,2))/2
        assert 0<u<1
        z=k0**2*(1-u*u)*10**20
        if y == Q(47,100):
            assert u < Q('.3994222457')
            assert z > 1730449615**2
        print('N=34 y',y,'m+ upper (ceil x 1e10)',-((-10**10*u)//1),
              'Kc lower (floor x 1e10)',isqrt(z.numerator//z.denominator))


if __name__=="__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -I -B kernel.py b_nk_n1_to_34.csv")
    verify_constants()
    moment_obstruction()
    check_bisection()
    rounding_tests()
    rows(sys.argv[1])
