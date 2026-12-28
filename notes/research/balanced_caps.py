#!/usr/bin/env python3
"""Exact derivative bounds for the balanced section of HP^4.

The polynomials and their positive-coordinate substitutions are derived
in balanced_caps.md. A dictionary key (i, j) denotes the monomial x^i y^j.
Run with Python 3.9 or later. No third-party dependencies.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial


def rising(a, n):
    return factorial(a+n-1) // factorial(a-1)


def numerator():
    """Expand P(x,y). The positive-part cutoff is handled separately."""
    p = defaultdict(int)
    for i in range(5):
        for l in range(5-i):
            m = Fraction(comb(4, i) * comb(4-i, l)
                         * rising(i+2, l) * rising(2, 4-i-l),
                         rising(4, 4-i))
            for j in range(i+2):
                integral = Fraction(20 * comb(i+1, j) * factorial(j) * factorial(7-i),
                                    factorial(8-i+j))
                coefficient = 35 * Fraction(rising(6, 4), rising(4, 4)) * m * integral
                if coefficient.denominator != 1:
                    raise ArithmeticError("the factor 35 did not clear a denominator")
                # Expand (1-y)^i (x+y)^l x^(8-i+j) (1+x)^(4-i-l).
                for b in range(i+1):
                    for r in range(l+1):
                        for d in range(5-i-l):
                            v = coefficient.numerator * (-1)**b * comb(i, b)
                            v *= comb(l, r) * comb(4-i-l, d)
                            p[8-i+j+l-r+d, b+r] += v
    return p


def derivative(p):
    """R = (1+x)(dP/dx - dP/dy) - 13 P."""
    r = defaultdict(int)
    for (i, j), v in p.items():
        r[i, j] += (i-13) * v
        if i:
            r[i-1, j] += i * v
        if j:
            r[i, j-1] -= j * v
            r[i+1, j-1] -= j * v
    return r


def derivative_ratio(r, sign):
    """Return N and D for the given sign of y."""
    n, d = defaultdict(int), defaultdict(int)
    if sign == 1:
        for (i, j), v in r.items():
            for h in range(15):
                n[i, j+h] += v * comb(14, h)
                n[j+h, i] -= v * comb(14, h)
        for i in range(15):
            for j in range(15):
                d[i, j] = 35 * comb(14, i) * comb(14, j)
    else:
        n.update(r)
        for i in range(15):
            d[i, 0] = 35 * comb(14, i)
    return n, d


def upper_difference(n, d):
    """9(x-y)D - 5(2-x-y)^2 N."""
    p = defaultdict(int)
    for (i, j), v in d.items():
        p[i+1, j] += 9 * v
        p[i, j+1] -= 9 * v
    for (i, j), v in n.items():
        p[i, j] -= 20 * v
        p[i+1, j] += 20 * v
        p[i, j+1] += 20 * v
        p[i+2, j] -= 5 * v
        p[i, j+2] -= 5 * v
        p[i+1, j+1] -= 10 * v
    return p


def check_coefficients(p, sign, label):
    """Substitute y = sign*x*v and test nonnegativity on the unit square."""
    # (i,j) -> (i+j,j) is injective.
    q = {(i+j, j): value * sign**j for (i, j), value in p.items() if value}
    if any(i > 32 or j > 20 for i, j in q):
        raise ArithmeticError("bidegree exceeds (32,20)")
    out = [[0]*21 for _ in range(33)]
    for (i, j), value in q.items():
        for a in range(i, 33):
            h = value * comb(32-i, a-i)
            for b in range(j, 21):
                out[a][b] += h * comb(20-j, b-j)
    if any(c < 0 for row in out for c in row):
        raise ArithmeticError(f"negative coefficient for sign {sign}, {label}")
    print(f"sign {sign:+d}, {label}: all 693 coefficients nonnegative")


def main():
    r = derivative(numerator())
    for sign in (1, -1):
        n, d = derivative_ratio(r, sign)
        check_coefficients(n, sign, "lower bound")
        check_coefficients(upper_difference(n, d), sign, "upper bound")
    bound = Fraction(5, 256) + Fraction(9, 40) * (Fraction(1, 8) - Fraction(1, 9))
    if not (bound == Fraction(29, 1280) and bound < Fraction(1, 44)):
        raise ArithmeticError("final comparison failed")
    print(f"Every projective cap has mass at most {bound} < 1/44.")


if __name__ == "__main__":
    main()
