#!/usr/bin/env python3
"""Certify the two cap probabilities in mixed_caps.md with exact integers.

Run with Python 3.9 or later. No third-party dependencies.
"""

from fractions import Fraction
from math import factorial

D = 1 << 32  # common denominator of the lower bounds for q, 1-q, p, z


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cosine_series(x, last):
    """Even Maclaurin polynomial through x^(2*last)."""
    return sum((-1)**i * x**(2*i) / factorial(2*i) for i in range(last + 1))


def angular_cells(n):
    """Lower bounds for q and 1-q, each in units of 1/D."""
    for i in range(n):
        lo = Fraction(333*i, 106*n)
        hi = Fraction(355*(i+1), 113*n)
        lower_q = 0 if i+1 == n else max(0, D * (1 + cosine_series(hi, 7)) // 2)
        lower_complement = max(0, D * (1 - cosine_series(lo, 8)) // 2)
        require(lower_q + lower_complement <= D, "inconsistent angular bounds")
        yield lower_q, lower_complement


def complex_term(u, p, z):
    """40 D^6 times the integrated lower bound."""
    t = D - z
    return z**4 * (4*D**2 + 18*p*(D+4*t) + 9*(3*D+u)*z)


def quaternionic_term(u, p, z, complement):
    """8 D^11 times the integrated lower bound with angular weight."""
    t = D - z
    first = 8*p**2 * (168*t**3 + 84*t**2*z + 24*t*z**2 + 3*z**3)
    second = 8*p*(D+3*u)*z * (28*t**2 + 8*t*z + z**2)
    third = (3*u**2 + 2*u*D + 3*D**2)*z**2 * (8*t+z)
    return 2 * complement * z**5 * (first + second + third)


def certify(m, n, claimed):
    """Check all n radial intervals, using n angular intervals for each."""
    require(m in (2, 4) and D % n == 0, "bad parameters")
    a = 4 if m == 2 else 2
    dimension = a*(a+1)//2 + 3 + 3*m + 3*a*m - 1
    require(dimension == (42 if m == 2 else 41), "dimension mismatch")
    require(claimed * (dimension+1) > 10**8, "claimed fraction too small")

    angles = list(angular_cells(n))
    denominator = n * (40*D**6 if m == 2 else 8*D**11)
    sums = []
    for j in range(n):
        u = j * D // n
        v = (j+1) * D // n
        total = 0
        for q, complement in angles:
            d = u*D + (D-u)*q  # denominator D^2
            if 2*d <= D**2:
                continue
            z = D * (2*d - D**2) // (2*d)
            p = (D-v) * q // D
            if m == 2:
                total += complex_term(u, p, z)
            else:
                total += quaternionic_term(u, p, z, complement)
        require(10**8 * total > claimed * denominator,
                f"lower bound fails at radial interval {j}")
        sums.append(total)
    lower = 10**8 * min(sums) // denominator
    print(f"d={dimension}, n={n}, worst interval {sums.index(min(sums))}, "
          f"probability > {lower}/10^8 > 1/{dimension+1}")


if __name__ == "__main__":
    certify(2, 256, 2329602)
    certify(4, 128, 2466371)
