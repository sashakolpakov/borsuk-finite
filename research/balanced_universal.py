#!/usr/bin/env python3
"""A verified lower bound for every radial law on the balanced section.

Run with python-flint 0.9.0. All integration errors are added outwards.
See balanced_universal.md for the reduction and balanced_quadrature.md
for the proof of the scalar quadrature error.
"""

from math import comb
from flint import arb, arb_poly, ctx

K = 32
DEGREE = K + 4


def jacobi(j, n, x):
    """P_n^(3,j+1)(2x-1)."""
    return sum(comb(n+3, i) * comb(n+j+1, n-i) * x**i * (x-1)**(n-i)
               for i in range(n+1))


def moment(poly):
    return sum(c / (i+1) for i, c in enumerate(poly.coeffs()))


def pairs():
    for j in range(K+1):
        last = (K-j)//2
        for m in range(last+1):
            for n in range(max(0, m-2), m+1):
                yield j, n, m


def radial_data():
    x = arb_poly([0, 1])
    p = {(j, m): jacobi(j, m, x) for j, m in {(j, m) for j, _, m in pairs()}}
    rev = {k: f(1-x) for k, f in p.items()}
    prim = {m: (x * (1-x)**3 * p[0, m]).integral() for m in range(K//2+1)}
    ip = {m: f.right_shift(2)(1-x) for m, f in prim.items()}
    return p, rev, prim, ip


def roots(n):
    for i in range(n):
        a, w = arb.legendre_p_root(n, i, weight=True)
        yield (1+a)/2, w/2


def reverse_integrals(h, eta, sqrt_u):
    """Coefficients at D-k are integrals of v^k sqrt(D(v)) dv."""
    beta = arb(2)/3
    c = []
    fac = sqrt_u*h
    for k in range(DEGREE+1):
        c.append(fac * beta * (-eta).hypgeom_2f1(-.5, k+1, k+2.5))
        fac *= h
        beta = beta*(2*k+2)/(2*k+5)
    return arb_poly(c[::-1])


def node(u, rev, prim, ip):
    """Inner integrals J_jm at one outer node."""
    pi = arb.pi()
    l = arb(2)/5
    s = (1+24*u*u)/25
    U = 4*l*l*(s-l*l/4)
    V = 2*l*l*(1+s)
    W = (1-s)**2
    h = 2*U/(V+(V*V+4*W*U).sqrt())
    eta = W*h*h/U
    root = U.sqrt()
    mu = reverse_integrals(h, eta, root)
    v = arb_poly([0, 1])
    cdf = ((root/(l*l)).atan() - root/(4*s))/pi
    f = mu*((1-s)*(2-v)+l*l)*(1/(4*pi*l*l))
    out = {(0, m): s*prim[m](1)*cdf - (f*ip[m])[DEGREE] for m in prim}
    # R_j=(st)^(j/2) U_j(C) and its rescaled angular derivative D_j.
    x = ((1-s)*v+l*l)*(1/l)
    st = s*(1-v)
    one = arb_poly([1])
    r0, r1 = one, x
    d0, d1 = arb_poly([]), 2*one
    f = mu * arb_poly([U, -V, -W]) * (2/(pi*(2*l)**3))
    for j in range(1, K+1):
        a = (f*d1)*(arb(1)/(j*(j+2)))
        for m in range((K-j)//2+1):
            out[j, m] = (a*rev[j, m])[DEGREE-3]
        d0, d1 = d1, 2*r1+x*d1-st*d0
        r0, r1 = r1, x*r1-st*r0
    return s, out


def coefficients(order, err):
    p, rev, prim, ip = radial_data()
    vals = {k: arb(0) for k in pairs()}
    for u, w in roots(order):
        s, inner = node(u, rev, prim, ip)
        factor = 400*w*(48*u/25)*(1-s)**3
        first = {k: factor*g(s) for k, g in p.items()}
        for j, n, m in vals:
            vals[j, n, m] += first[j, n] * inner[j, m]
    for key in vals:
        vals[key] += arb(0, err)
    return vals


def assemble(vals):
    """Return the projected expectation polynomial, weight bound, test norm."""
    x = arb_poly([0, 1])
    p = {(j, m): jacobi(j, m, x) for j, m in {(j, m) for j, _, m in vals}}
    mu = 20*x*(1-x)**3
    weight = 325 - 1050*x + 868*x*x
    total = moment(weight*mu)
    if not (4*325*868 > 1050**2 and total > 0):
        raise ArithmeticError("invalid density")
    weight = weight*(1/total)
    norm = {(j, m): moment(mu*x**j*f**2) for (j, m), f in p.items()}
    out = arb_poly([])
    for (j, n, m), a in vals.items():
        q = (p[j, n]*p[j, m]).left_shift(j)
        d = comb(n+3, 3)*comb(m+3, 3)
        w = moment(q*mu*weight)
        out += (1 if m == n else 2)*(j+1)*a*w/(norm[j,n]*norm[j,m]*d)*q
    return out, 325/total, vals[0, 0, 0].sqrt()


def interval_lower(poly, i):
    """Bernstein basis on [i/64,(i+1)/64]."""
    y = poly(arb_poly([i,1])*(arb(1)/64))
    vals = [sum(y[m]*comb(a,m)/comb(K,m) for m in range(a+1))
            for a in range(K+1)]
    return min(v.lower() for v in vals)


def certify():
    import balanced_quadrature as rule
    from balanced_tail import tail_bounds

    if K != 32 or K > rule.DEGREE_LIMIT or rule.certify() * 10**24 >= 1:
        raise ArithmeticError("quadrature range or error")
    bounds = tail_bounds()
    if len(bounds) != 32:
        raise ArithmeticError("missing intervals")
    with ctx.workprec(230):
        vals = coefficients(rule.N, "1e-24")
        poly, price, norm = assemble(vals)
        if not (price < 4 and norm < 1):
            raise ArithmeticError("invalid operator norms")
        lower = []
        for i, tail in enumerate(bounds):
            loss = price * norm * arb(tail).sqrt()
            local = interval_lower(poly, i) - loss
            if not local > arb(1)/43:
                raise ArithmeticError(f"unproved interval {i}: {local}")
            lower.append(local.lower())
        b = min(lower)
        if not b > arb(23292075)/10**9 or not b/(1+b) > arb(227619)/10**7:
            raise ArithmeticError("target lower bound")
        print("32 intervals certified. Uniform mass for z <= 1/2 exceeds",
              (b*10**9).floor().unique_fmpz(), "/ 10^9.")
        print("Guaranteed independent mass exceeds",
              (b/(1+b)*10**9).floor().unique_fmpz(), "/ 10^9 > 1/44.")


if __name__ == "__main__":
    ctx.threads = 1
    certify()
