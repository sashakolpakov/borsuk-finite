#!/usr/bin/env python3
"""Rational lower bound for a non-cap independent set on the balanced section."""

from fractions import Fraction as Q
from math import isqrt

N = 24
L = Q(17, 40)
SCALE = 10**9


def sqrt_lower(x):
    return Q(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def phase_lower(c):
    if c < 0:
        raise ArithmeticError("negative conditional mean")
    if c >= 1:
        return Q(0)
    return (Q(7, 11) * (1 - c) * sqrt_lower(1 - c)
            * (Q(2, 5) * sqrt_lower(1 + c) + Q(4, 15) * sqrt_lower(Q(2))))


def cells(degree, normalizer, orders):
    # Density normalizer * x^(degree-1) (1-x^step).
    step = 2 if degree == 4 else 1
    for i in range(N):
        a, b = Q(i, N), Q(i + 1, N)

        def power(d):
            return (b**d - a**d) / d

        def moment(k):
            return normalizer * (power(degree + k) - power(degree + k + step))

        mass = moment(0)
        yield (mass, *(moment(k) / mass for k in orders))


def lower_bound():
    radii = list(cells(4, 12, (-1, 1)))
    split = list(cells(8, 72, (-1, -2)))
    for law in (radii, split):
        if sum(row[0] for row in law) != 1:
            raise ArithmeticError("incorrect mass")
    total = Q(0)
    for i, (p, a, b) in enumerate(radii):
        for j, (q, c, d) in enumerate(radii[:i + 1]):
            for w, h, k in split:
                threshold = ((k + L**2)*a*c - h*(a*d + b*c) + b*d) / (2*L)
                total += (1 if i == j else 2) * p*q*w * phase_lower(threshold)
    return total


if __name__ == "__main__":
    value = lower_bound()
    if not value > Q(23, 1000) > Q(1, 44):
        raise ArithmeticError("insufficient probability")
    print(f"Independent mass at least {value * SCALE // 1}/{SCALE} > 23/1000 > 1/44.")
