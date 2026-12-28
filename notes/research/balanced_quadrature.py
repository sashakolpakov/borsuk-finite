#!/usr/bin/env python3
"""Analytic error of the outer Gauss–Legendre rule in balanced_quadrature.md.

Only exact rational arithmetic is required. Node, weight and inner integral
enclosures must be supplied separately by the calling computation.
"""

from fractions import Fraction as Q


N = 400
RHO = Q(7, 5)
DEGREE_LIMIT = 32
ERROR = Q(1, 10**30)


def require(ok, step):
    if not ok:
        raise ArithmeticError(step)


def certify():
    """Return a uniform absolute error bound as a Fraction, or raise."""
    rho = RHO
    ell = Q(2, 5)
    require(rho > 1 and N > 0, "invalid ellipse or quadrature order")
    u = Q(1, 2) + (rho + 1/rho)/4
    im_u = (rho - 1/rho)/4
    s_min = (1 - 24*im_u**2)/25
    s_max = (1 + 24*u**2)/25
    im_s = 48*u*im_u/25
    require(s_min > Q(1, 100) and s_max < Q(11, 10), "bounds for s")
    require(im_s < ell and 24*(1 + u**2)/25 < 2, "bounds for A")
    require(48*u/25 < 2, "derivative of s")
    require(Q(384, 625)*u**2 < Q(7, 10), "bound for U")
    require(Q(8, 25)*(1 + s_max) < 1, "bound for V")
    require(Q(64, 25)*s_max*(4 + ell**2) < 4**2, "discriminant root")
    den = Q(8, 25)
    require(2*Q(7, 10)/den < 5, "bound for h")
    require((1 + 2*4)/den < 32, "bound for 1 + eta*y")
    require(Q(7, 10)*32 < 5**2, "bound for sqrt(D)")
    require(5*u < 6 and 5*im_u <= Q(6, 7), "arctangent argument")
    require(6*7**2 < 300, "arctangent integral")
    require(2*(1 + 6) + ell**2 < 15, "scalar block numerator")
    require(1/(4*ell**2) < 2, "scalar block factor")
    require(s_max*6 < 7 and (2*5 + ell**2)/ell < 26, "Chebyshev inputs")
    require(7 <= 26**2 and 2/(3*3*(2*ell)**3) < 1, "Chebyshev factor")

    # The bound uses the maximal admissible n,m at each fixed j.
    def jacobi(j, radius):
        index = (DEGREE_LIMIT - j)//2
        return 2**(2*index + j + 4)*radius**index

    common = 2*400*2**3
    scalar = common*jacobi(0, 2)*(
        2*jacobi(0, 1)*(300 + 25)
        + 5*5**3*jacobi(0, 6)*15*5*2)
    bounds = [scalar]
    for j in range(1, DEGREE_LIMIT + 1):
        chebyshev = 2*j*2**j*26**(j - 1)
        bounds.append(common*jacobi(j, 2)*5**7*jacobi(j, 6)*chebyshev)
    maximum = max(bounds)
    require(maximum < 2**285, "integrand bound")
    error = 4*maximum*rho**(1 - 2*N)/(rho - 1)
    require(0 < error < ERROR, "outer Gauss–Legendre error")
    return error


if __name__ == "__main__":
    certify()
    print(f"Outer Gauss–Legendre error < 10^(-30) at N={N}, degrees <= {DEGREE_LIMIT}.")
