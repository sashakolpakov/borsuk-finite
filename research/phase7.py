#!/usr/bin/env python3
"""Exact cap mass certificate for seven independent uniform phases."""

from fractions import Fraction as Q
from math import factorial, prod


def atan_partial(q, degree):
    """Taylor sum of arctan(1/q) up to the term indexed by degree."""
    return sum(Q((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(degree+1))


def rising(a, n):
    return prod(a+j for j in range(n))


def moment_coefficients(n):
    # Truncated seventh power of the series in the Dirichlet moments.
    step = [rising(Q(1, 2), k)**2 / Q(factorial(k)) for k in range(n+1)]
    c = [Q(1)] + [Q(0)]*n
    for _ in range(7):
        c = [sum(c[j]*step[k-j] for j in range(k+1)) for k in range(n+1)]
    return c


def cap(c, r, root_lo, scale_lo, mean_lo, loss_hi, overlap, target):
    t = (7-r)/2
    if not 2*(r/7)**2-1 >= overlap or not Q(7, 10) < r/7:
        raise ArithmeticError("threshold")
    if not (r/7)**2 < Q(7, 8) * Q(19, 25)**2:
        raise ArithmeticError("five-coordinate comparison")
    if not 0 < root_lo**2 < r or not 1 < t < r:
        raise ArithmeticError("radius bounds")
    if not root_lo*t**3 / (6 * Q(355, 113)**3) > scale_lo:
        raise ArithmeticError("scale")

    prefactor = [1, Q(3, 2), -Q(5, 8), Q(7, 16), -Q(45, 128)]
    mean = Q(0)
    for k, coefficient in enumerate(c):
        bracket = sum(a * (t/r)**j * rising(Q(1, 2), j) / rising(4+k, j)
                      for j, a in enumerate(prefactor))
        mean += coefficient * t**k / rising(4, k) * bracket
    if not mean > mean_lo:
        raise ArithmeticError("unrestricted polynomial mean")

    # Square the upper bound on the lost integral to avoid fractional powers.
    b = sum(t**k * rising(Q(1, 2), k) / factorial(k) for k in range(len(c)))
    tail_sq = (Q(2, 7) * Q(16, 15))**2 * t * (1-1/t)**7
    if not 1 + 3*(t-1)/(2*r) < Q(101, 100):
        raise ArithmeticError("prefactor on discarded region")
    if not (7*b*Q(101, 100))**2 * tail_sq < loss_hi**2:
        raise ArithmeticError("lost integral")
    simple = scale_lo*(mean_lo-loss_hi)
    if not simple > target > Q(1, 43):
        raise ArithmeticError("insufficient lower bound")
    print(f"Overlap <= {overlap}, cap mass > {simple} > {target} > 1/43.")


def certificate():
    # Machin's identity and the alternating series.
    pi_lo = 16*atan_partial(5, 5) - 4*atan_partial(239, 2)
    pi_hi = 16*atan_partial(5, 4) - 4*atan_partial(239, 1)
    if not 3 < pi_lo < pi_hi < Q(355, 113):
        raise ArithmeticError("pi bounds")

    if not Q(19, 10)**2 < Q(19, 5):
        raise ArithmeticError("five-coordinate threshold")
    if not Q(19, 10)*Q(3, 5)**2 / (2*Q(355, 113)**2) > Q(34, 1000):
        raise ArithmeticError("five-coordinate scale")
    c = moment_coefficients(80)
    cap(c, Q("4.95"), Q("2.22485"), Q("0.0128786"), Q("1.81242"),
        Q("0.00012"), Q(1, 9800), Q("0.02333"))
    cap(c, Q("4.95205"), Q("2.22532"), Q("0.01284279"), Q("1.81092"),
        Q("0.00010"), Q("0.00093"), Q("0.0232559"))


if __name__ == "__main__":
    certificate()
