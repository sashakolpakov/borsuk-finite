#!/usr/bin/env python3
"""Uniform fourth-power tails for T_z from balanced_operator.md.

Requires python-flint 0.9.0.  The returned Arb endpoints are upper
bounds for the sums themselves, before taking any square roots.
"""

from math import comb, lcm

from flint import arb, ctx, fmpz_poly

ctx.threads = 1

CUTOFF = 28
DEGREE = 210
TERMS = 80
SCALE = 1 << 96


def _jacobi(n, j):
    """P_n^(3,j+1)(2z-1), with integer coefficients in ascending order."""
    coefficient = (-1)**n * comb(n+j+1, n)
    coefficients = [coefficient]
    for i in range(1, n+1):
        coefficient = (-coefficient * (n-i+1) * (n+j+4+i)) // (i * (j+1+i))
        coefficients.append(coefficient)
    return fmpz_poly(coefficients)


def _spectral_polynomials():
    """Return C, C² times the truncated square sum, and C⁴ times the band sum."""
    normalizers = [comb(n+3, 3) for n in range(DEGREE//2+1)]
    common = lcm(*normalizers)
    squares = fmpz_poly()
    fourths = fmpz_poly()
    for n, normalizer in enumerate(normalizers):
        row2 = fmpz_poly()
        row4 = fmpz_poly()
        for j in range(DEGREE-2*n+1):
            p = _jacobi(n, j)
            p2 = p*p
            weight = (j+1)**2
            row2 += (p2 * weight).left_shift(j)
            if j+2*n > CUTOFF:
                row4 += (p2*p2 * weight).left_shift(2*j)
        ratio = common // normalizer
        squares += row2 * ratio**2
        fourths += row4 * ratio**4
    return common, squares, fourths


def _hilbert_majorant():
    """Scale the first TERMS coefficients of (1-z)^2 ||T_z||_HS^2 upwards."""
    remainder = arb.pi()**2 / 6 - 1
    coefficients = []
    for q in range(TERMS):
        b = q+2
        remainder -= arb(1) / (b*b)
        jq = b*b * remainder - b + arb(1)/2
        coefficient = 18 * (q+1) * jq
        rounded = (SCALE * coefficient).upper().ceil().unique_fmpz()
        if rounded is None or rounded < 0:
            raise ArithmeticError("failed to enclose Hilbert series coefficient")
        coefficients.append(rounded)
    return fmpz_poly(coefficients)


def _cell_bounds(poly, denominator):
    """Upper bounds for poly(z)/denominator on [i/64,(i+1)/64]."""
    d = poly.degree()
    # Integral coefficients of 64^d poly(t/64).
    scaled = fmpz_poly([p << (6*(d-j)) for j, p in enumerate(poly)])
    scale = denominator << (6*d)
    binomials = [comb(d, k) for k in range(d+1)]
    shift = fmpz_poly([1, 1])
    for i in range(32):
        local = scaled if i == 0 else scaled(fmpz_poly([i, 1]))
        # t^d local(1/t) evaluated at t=1+u.  Its coefficients
        # divided by binom(d,k) are the reversed Bernstein coefficients.
        transformed = fmpz_poly(local.coeffs()[::-1])(shift)
        top, bottom = transformed[0], 1
        for k in range(1, d+1):
            if transformed[k] * bottom > top * binomials[k]:
                top, bottom = transformed[k], binomials[k]
        if top < 0:
            raise ArithmeticError("negative spectral upper bound")
        yield arb(top) / (scale * bottom)


def tail_bounds():
    """Give 32 dyadic upper bounds on sum_{j+2n>28} (j+1)^2 lambda_nj(z)^4.

    Entry i applies on the entire closed interval [i/64, (i+1)/64].
    """
    with ctx.workprec(192):
        common, squares, fourths = _spectral_polynomials()
        # Subtract polynomials before interval evaluation to preserve cancellation.
        residual = (_hilbert_majorant() * common**2
                    - squares * fmpz_poly([1, -2, 1]) * SCALE)
        remainder_bounds = _cell_bounds(residual, SCALE * common**2)
        band_bounds = _cell_bounds(fourths, common**4)
        result = []
        for i, (h, band) in enumerate(zip(remainder_bounds, band_bounds)):
            b = arb(i+1)/64
            residual_square_sum = h/(1-b)**2 + 9*b**TERMS/(1-b)**3
            bound = (band + residual_square_sum**2).upper()
            if not bound.is_finite() or not bound > 0:
                raise ArithmeticError(f"bad bound for cell {i}")
            result.append(bound)
        return result


if __name__ == "__main__":
    bounds = tail_bounds()
    if (len(bounds) != 32 or not bounds[22] < arb("1.6e-7")
            or not bounds[31] < arb("1e-5")):
        raise ArithmeticError("target comparison failed")
    for i, bound in enumerate(bounds):
        print(f"[{i}/64, {i+1}/64]  {bound}")
