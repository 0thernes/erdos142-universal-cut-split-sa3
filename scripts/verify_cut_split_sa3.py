"""Exact, independent check of the rational one-step charge, cycle and numerical comparisons.

See paper/main.tex for the reduction to intervals of d. No floating-point
comparisons, optimization solver, Lean outputs or assertions removed by -O.
"""
from fractions import Fraction as F

CAP = F(31, 40)
SLOPE = F(337, 50)
LOWER = F(19897, 2960)
LINES = ((0, 0), (1, 0), (F(1, 2), 0), (CAP, 0), (CAP, -1),
         *((2*t, -2-t) for t in (F(1, 2), CAP, F(1))))


def check(ok, where):
    if not ok:
        raise ValueError(where)


def phi3(b):
    if b <= F(1, 2):
        return 2*b
    if b <= CAP:
        return F(221, 110)*b - F(1, 220)
    return F(89, 90)*b + F(283, 360)


def slack(b, d, slope):
    check(0 <= b <= 1 and 0 <= d < 2, (b, d))
    c = min(1, (b + 2*d)/(2-d))
    return phi3(b) - phi3(c) + slope*2*d/(4-d) - min(CAP, b+d)


def cuts():
    ds = {F(0), F(2)}
    for a, m in LINES:
        for u, v in LINES:
            if m != v:
                x = F(a-u, v-m)
                if 0 < x < 2:
                    ds.add(x)
    return sorted(ds)


def nonnegative(f, left, right, depth=0):
    # Recover cubic Bernstein coefficients from values at 0, 1/3, 2/3, 1.
    h = (right-left)/3
    a, b, c, d = [f(left+i*h) for i in range(4)]
    check(min(a, b, c, d) >= 0, ('negative slack', left, right, a, b, c, d))
    x, y = 27*b - 8*a - d, 27*c - a - 8*d
    p, q = (2*x-y)/18, (2*y-x)/18
    check(8*f((left+right)/2) == a+3*p+3*q+d, 'cubic reconstruction')
    if min(p, q) >= 0:
        return 1
    check(depth < 20, ('inconclusive subdivision', left, right))
    mid = (left+right)/2
    return nonnegative(f, left, mid, depth+1) + nonnegative(f, mid, right, depth+1)


def certificate(slope):
    check(phi3(0) == 0 and phi3(1) == F(71, 40), 'endpoints')
    check(phi3(F(1, 2)) == F(221, 220)-F(1, 220), 'first join')
    check(phi3(CAP) == F(89, 90)*CAP+F(283, 360) == F(6831, 4400), 'second join')
    ds = cuts()
    pieces = 0
    for left, right in zip(ds, ds[1:]):
        for a, m in LINES:
            if not 0 <= a+m*(left+right)/2 <= 1:
                continue

            def polynomial(d):
                # The bounded slack times (2-d)(4-d) extends by zero to d=2.
                return F(0) if d == 2 else (2-d)*(4-d)*slack(a+m*d, d, slope)

            pieces += nonnegative(polynomial, left, right)
    return len(ds)-1, pieces


def mesh():
    # Each cut uses the complementary index 54-a. Each packing uses c=2*a+b.
    cuts54 = [(8, a) for a in (32, 36, 45, 44, 43, 34)] + [
        (20, 42), (20, 30), (24, 41), (24, 28), (24, 40)]
    packs = [(8, 14, j) for j in (11, 9, 10)] + [
        (8, 37, 34), (8, 43, 22), (8, 45, 18), (8, 44, 20), (8, 38, 32),
        (20, 42, 24), (20, 39, 30), (24, 40, 28), (24, 41, 26),
        (4, 36, 36), (12, 13, 13), (10, 12, 12), (5, 36, 36)]
    coeff = [0]*109
    for weight, a in cuts54:
        coeff[54] -= weight
        coeff[a] += weight
        coeff[54-a] += weight
    for weight, a, b in packs:
        coeff[2*a+b] += weight
        coeff[a] -= weight
        coeff[b] -= weight
    check({i: v for i,v in enumerate(coeff) if v} == {54: -160, 108: 137}, 'mesh balance')
    for n in range(54):
        m = [(i*n+27)//54 for i in range(109)]
        check(all(m[a]+m[54-a] >= n for _,a in cuts54), ('rounded cuts', n))
        check(all(m[b] <= m[a] and 2*m[a]+m[b] <= m[2*a+b]+1 for _,a,b in packs),
              ('rounded packings', n))
    print('Mesh weights cancel and rounding passes for every residue modulo 54')


def cycle():
    # If the same potential works at both steps it cancels around this loop.
    steps = [(F(0), F(37, 50), F(37, 100), F(37, 50)),
             (F(111, 274), F(37, 100), F(37, 50), CAP)]
    for j,(d,b,c,loss) in enumerate(steps):
        check(0 <= d < 2 and 0 <= b <= 1 and 0 <= c <= 1, 'cycle domain')
        check(c == steps[1-j][1] and (2-d)*c <= b+2*d and loss <= min(CAP,b+d), 'cycle')
    total = sum(2*d/(4-d) for d,*_ in steps)
    check(total == F(222, 985) and sum(e[-1] for e in steps)/total == LOWER, 'cycle ratio')
    check(LOWER < SLOPE < F(487729, 72240) < F(169, 25) < F(34, 5) < 7, 'slope order')


def arithmetic():
    coeffs = [112, -24, -8, -8, -16, -120, -252, -10, 112, -122, 168, 168]
    check(len(coeffs) == 12 and sum(coeffs) == 0 and 8+8-16 == 0, 'cancellation')
    check(F(7776, 20165) - F(952, 2475) == F(9704, 9981675), 'gap')
    ratio = F(23*320047651484154131256, 1221612038034493144412)
    check(6025723 < 1000000*ratio < 6025724 < 6920849, 'rational bracket')
    check(6920849-6025724 == 895125, 'margin')


if __name__ == '__main__':
    mesh()
    cycle()
    arithmetic()
    intervals, leaves = certificate(SLOPE)
    print('Exact cubic check:', intervals, 'intervals,', leaves, 'nonnegative Bernstein pieces')
    samples = [slack(F(i,100), F(j,100), SLOPE) for i in range(101) for j in range(101)]
    check(min(samples) >= 0, 'finite grid')
    print(len(samples), 'grid points, exact two-step ratio', LOWER, 'and numerical comparisons passed')
    try:
        certificate(F(67,10))
    except ValueError as exc:
        if not isinstance(exc.args[0], tuple) or exc.args[0][0] != 'negative slack':
            raise
        print('Negative control rejected slope 67/10 at a rational test point')
    else:
        raise RuntimeError('negative control passed unexpectedly')
