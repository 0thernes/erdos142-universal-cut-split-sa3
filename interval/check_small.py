"""Independent small-interval check. Uses only Python's standard library."""
from fractions import Fraction
from math import log


def maxima(k, n):
    # Every subset appears once. Its highest set bit fixes its shortest prefix.
    forbidden = [sum(1 << (i + d*j) for j in range(k))
                 for d in range(1, n)
                 for i in range(n - (k-1)*d)]
    r = [0] * (n+1)
    for mask in range(1 << n):
        if all(mask & pat != pat for pat in forbidden):
            s = mask.bit_length()
            r[s] = max(r[s], mask.bit_count())
    for i in range(1, n+1):
        r[i] = max(r[i], r[i-1])
    return r


def check(ok):
    if not ok:
        raise ValueError("Finite interval check failed")


def main():
    A = Fraction(94417, 56100)
    check(A == Fraction(18,25) + Fraction(8,17) + Fraction(8,33) + Fraction(1,4))
    check(Fraction(81,50) < A)
    check(Fraction(8,3) + Fraction(5,2) + Fraction(168,25) == Fraction(1783,150))
    check(Fraction(13,60) - Fraction(1,4) == -Fraction(1,30))
    blocks = lines = 0
    for k in range(3, 7):
        r = maxima(k, 16)
        L = [max(Fraction(r[x] + r[n-x], r[n]) - 1
                 for n in range(2**j, 2**(j+1)+1) for x in range(n+1))
             for j in range(4)]
        if k == 3:
            check([r[i] for i in (5, 8, 10, 16)] == [4, 4, 5, 8])
            witness = Fraction(2*r[5], r[10])-1
            check(2*r[8] == r[16] and L[3] >= witness == Fraction(3,5))
            check(witness > Fraction(599,1000))
            print("k=3, a=3, H=1, split (5,5), drop 0, loss", witness)
            # Replacing 13/30 by 29/100 fails for m=10, x=5.
            check(100*10*r[5] > (100*5+29*10)*r[10])
        for m in range(1, 17):
            for x in range(17):
                check(30*m*r[x] <= (30*x + 13*m)*r[m])
                lines += 1
        for m in range(17):
            for n in range(9*m//8 + 1):
                for x in range(n+1):
                    if x <= 16 and n-x <= 16:
                        check(13*(r[x]+r[n-x]) <= 25*r[m])
        for a in range(5):
            for h in range(5-a):
                loss = sum(L[a:a+h], Fraction(0))
                ratio = Fraction((1 << h) * r[1 << a], r[1 << (a+h)])
                # For positive drops this is a floating-point smoke test only.
                if ratio == 1:
                    check(0 <= loss <= Fraction(81,50))
                    if h >= 3:
                        check(loss <= Fraction(81,50)-Fraction(1,30*(1 << (h-3))))
                else:
                    drop = log(ratio)
                    check(drop-1e-12 <= loss <= 81/50+(1783/150)*drop+1e-12)
                    if h >= 3 and drop <= 1/32:
                        check(loss <= 81/50-2**(3-h)/30+(1783/150)*drop+1e-12)
                blocks += 1
    print("PASS", lines, "affine inequalities, negative control rejected")
    print("PASS", blocks, "blocks, k=3..6, endpoint at most 16")


if __name__ == "__main__":
    main()
