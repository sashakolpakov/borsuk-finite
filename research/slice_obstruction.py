#!/usr/bin/env python3
"""Check the uniform independent-set bound proved in slice_obstruction.md.

All comparisons and probability bounds use integers. Run with Python 3.9+.
"""

N = 256  # angular subdivision
T = 3200  # denominator of the square root parameters
# One common test parameter per band, followed by its subdivision endpoints.
BANDS = (
    (512, (0, 992)),
    (1088, (800, 1040, 1280)),
    (1312, (1088, 1240, 1392)),
    (1408, (1248, 1300, 1352, 1404, 1456)),
    (1448, (1344, 1424, 1464, 1504)),
    (1488, (1408, 1444, 1480, 1516, 1534, 1552)),
    (1536, (1456, 1492, 1528, 1564, 1600)),
    (1584, (1504, 1548, 1592, 1636, 1658, 1680)),
    (1648, (1584, 1636, 1688, 1740, 1792)),
    (1760, (1696, 1856, 1936, 2016)),
    (2080, (1888, 2152, 2416, 2680, 2944)),
    (2560, (2304, 3200)),
)
Q = 10**6  # denominator of radial endpoints
W = 10**10  # denominator of angular weight lower bounds


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def coefficients(lo, hi, u, j, sign, s):
    """A r² + B r − C at (u/T,j/N) after clearing 32 T⁴ d² N²."""
    d = N*N + j*j
    x = sign * (N*N - j*j)
    y = 2*j*N
    a = (32*T*T*d*d - u*u*(68*d*d+120*x*y))*N*N*T*T
    b = s*u*(140*x+84*y)*d*N*N*T*T
    c = ((16*T**4 + 49*s*s*T*T - 64*s*s*u*u + 16*u**4 + 32*s**4
          + 16*s*s*(hi-lo)**2)*N*N + 32*(5*u*u+6*u*s)*T*T)*d*d
    return a, b, c


def positive(a, b, c, r):
    """Strict positivity of the cleared quadratic at radius r/Q."""
    return a*r*r + b*r*Q > c*Q*Q


def radial_interval(a, b, c):
    """Find candidate integer endpoints. We recheck them before counting."""
    if a >= 0:
        m = Q
    elif b <= 0:
        return Q, 0
    else:
        m = min(Q, (b*Q-a) // (-2*a))
    if not positive(a, b, c, m):
        return Q, 0
    low, left = 0, m
    while left-low > 1:
        mid = (low+left) // 2
        if positive(a, b, c, mid):
            left = mid
        else:
            low = mid
    right, high = m, Q+1
    while high-right > 1:
        mid = (right+high) // 2
        if positive(a, b, c, mid):
            right = mid
        else:
            high = mid
    return left, right


def angular_weight(j):
    """Lower bound times W for the cell average of z²/(1+z²)³."""
    h, d = (2*j+1)**2, 4*N*N
    return max(0, W * (h*d**3 - (d+h)**3) // ((d+h)**3*d))


def tail(r):
    """Q¹⁴ times the radial probability above r/Q."""
    return (Q*Q-r*r)**6 * (Q*Q+6*r*r)


def bound(lo, hi, s):
    total = 0
    for j in range(N):
        for sign in (-1, 1):
            polys = [coefficients(lo, hi, t, z, sign, s)
                     for z in (j, j+1) for t in (lo, hi)]
            left, right = 0, Q
            for poly in polys:
                a, b = radial_interval(*poly)
                left, right = max(left, a), min(right, b)
            if left >= right:
                continue
            check(0 <= left < right <= Q, "invalid radius")
            for poly in polys:
                check(poly[2] > 0, "wrong constant sign")
                check(positive(*poly, left) and positive(*poly, right),
                      "uncertified radial interval")
            total += angular_weight(j) * (tail(left)-tail(right))
    return 56*total, 11*N*W*Q**14


def main():
    check(BANDS[0][1][0] == 0 and BANDS[-1][1][-1] == T, "incomplete range")
    check(44*228307 > 10**7, "requested bound below threshold")
    floors = []
    previous = None
    for s, cuts in BANDS:
        check(0 < s <= T and 0 <= cuts[0] < cuts[-1] <= T, "invalid band")
        if previous is not None:
            check(cuts[-1] > previous, "non-increasing right endpoints")
            check(40*(previous**2 - cuts[0]**2) >= T*T, "insufficient overlap")
        previous = cuts[-1]
        for lo, hi in zip(cuts, cuts[1:]):
            check(lo < hi, "non-increasing subdivision")
            p, q = bound(lo, hi, s)
            check(p*10**7 > 228307*q, f"insufficient bound on [{lo},{hi}]/{T}")
            floors.append(p*10**9 // q)
            print(f"s = {s}/{T}    [{lo:4d},{hi:4d}] / {T}   {floors[-1]} / 10^9")
    print(f"Minimum rounded down to billionths = {min(floors)} / 10^9")
    print("Verified independent mass > 228307/10^7 > 1/44 for t-bands of width 1/40.")


if __name__ == "__main__":
    main()
