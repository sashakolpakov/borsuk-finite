#!/usr/bin/env python3
"""Exact independent-set certificate for the 2+3 slice in slice_two.md.

No numerical libraries are needed. Run with Python 3.9+.
"""

from math import isqrt

T = 400
Q = 10**6
W = 10**10
# Lower and upper numerators of the u band and the cell count in each variable.
BANDS = ((256, 280, 56), (276, 292, 72), (288, 300, 88), (296, 306, 88),
         (302, 312, 120), (308, 318, 136), (314, 324, 144), (320, 330, 144),
         (326, 336, 136), (332, 342, 120), (338, 348, 104), (344, 354, 88),
         (350, 366, 104), (362, 380, 72), (376, 408, 72), (404, 450, 56))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def coefficients(n, lo, hi, u, j, i):
    """A r² + B r − C at (u/T,j/n,i/n) after clearing 1800 T⁴ d² n²."""
    d = n*n+j*j
    x, y = n*n-j*j, 2*j*n
    s = (lo+hi)//2
    endpoint = lo if 2*i*i >= n*n else hi
    a = ((1800*T*T*n*n + 1800*u*u*(n*n-i*i))*d*d
         - 25*u*u*i*i*(97*d*d+130*x*y))*T*T
    b = 360*s*u*i*n*d*(13*x+5*y)*T*T
    c = (((900*T*T + 1296*s*s + 450*(hi-lo)**2)*n*n + 1800*u*u*(n*n-i*i)
          + 4500*u*u + 5400*s*u)*T*T + 450*u*u*(hi*hi+T*T)
         - 900*u*u*(2*i*i-n*n)*endpoint**2)*d*d
    return a, b, c


def positive(a, b, c, r):
    return a*r*r + b*r*Q > c*Q*Q


def radial_interval(a, b, c):
    """Propose a radial interval using integer square roots."""
    if a == 0:
        return (c*Q//b+1, Q) if b > 0 else (Q, 0)
    disc = b*b+4*a*c
    if disc <= 0 or (a < 0 and b <= 0):
        return Q, 0
    root = isqrt(disc*Q*Q)
    if a > 0:
        return (root-b*Q)//(2*a)+1, Q
    return (b*Q-root)//(-2*a)+1, min(Q, (b*Q+root-1)//(-2*a))


def angular_weight(n, j):
    """Lower bound times W for the cell average of z²/(1+z²)³."""
    h, d = (2*j+1)**2, 4*n*n
    return max(0, W*(h*d**3 - (d+h)**3) // ((d+h)**3*d))


def first_cdf(n, i):
    """n⁶ times the probability of a ≤ i/n in the first block."""
    return i**4 * (3*n*n-2*i*i)


def tail(r):
    """Q¹⁰ times the probability of radius above r/Q in the second block."""
    return (Q*Q-r*r)**4 * (Q*Q+4*r*r)


def corner(n, lo, hi, j, i):
    polys = tuple(coefficients(n, lo, hi, u, j, i) for u in (lo, hi))
    bounds = [radial_interval(*p) for p in polys]
    return max(0, bounds[0][0], bounds[1][0]), min(Q, bounds[0][1], bounds[1][1]), polys


def count_cell(n, i, corners):
    left = max(c[0] for c in corners)
    right = min(c[1] for c in corners)
    if left >= right:
        return 0
    check(0 <= left < right <= Q, "invalid cell")
    for _, _, polys in corners:
        for a, b, c in polys:
            check(c > 0, "wrong constant sign")
            check(positive(a, b, c, left) and positive(a, b, c, right),
                  "uncertified radial interval")
    return (first_cdf(n, i+1)-first_cdf(n, i)) * (tail(left)-tail(right))


def bound(n, lo, hi):
    # Adjacent cells use the same corner polynomials. Keep just two rows.
    row = [corner(n, lo, hi, 0, i) for i in range(n+1)]
    total = 0
    for j in range(n):
        nxt = [corner(n, lo, hi, j+1, i) for i in range(n+1)]
        total += angular_weight(n, j) * sum(
            count_cell(n, i, (row[i], row[i+1], nxt[i], nxt[i+1]))
            for i in range(n))
        row = nxt
    return 56*total, 11*n*W*n**6*Q**10


def main():
    check(44*1139 > 50000, "requested bound below threshold")
    check(400*BANDS[0][0]**2 <= 171*T*T, "gap at the lower cap")
    check(80*BANDS[-1][1]**2 >= 101*T*T, "gap at the upper cap")
    floors = []
    previous = None
    for lo, hi, n in BANDS:
        check(0 < lo < hi and hi*hi <= 2*T*T and n > 0, "invalid band")
        check((lo+hi) % 2 == 0, "nonintegral midpoint")
        if previous is not None:
            check(previous < hi, "non-increasing right endpoints")
            check(80*(previous**2-lo**2) >= T*T, "insufficient overlap")
        previous = hi
        p, q = bound(n, lo, hi)
        check(p*50000 > 1139*q, f"insufficient bound on [{lo},{hi}]/{T}")
        floors.append(p*10**9 // q)
        print(f"[{lo:3d},{hi:3d}] / {T}   {floors[-1]} / 10^9")
    print(f"Minimum rounded down to billionths = {min(floors)} / 10^9")
    print("Verified independent mass > 1139/50000 > 1/44 on the 16 central bands.")


if __name__ == "__main__":
    main()
