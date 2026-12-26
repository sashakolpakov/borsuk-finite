"""Exact numerical and local checks. No simulation of the limiting theorem."""

from fractions import Fraction
from math import comb
from random import Random


def check_cap():
    # Integrating (1-s^2)^3 between 0 and 1/sqrt(2) gives a/sqrt(2).
    terms = [Fraction((-1)**i * comb(3, i), 2*i+1) for i in range(4)]
    a = sum(term / 2**i for i, term in enumerate(terms))
    b = sum(terms)
    ratio = a / b
    assert ratio == Fraction(177, 128)
    gap = (45*ratio.numerator)**2 - 2*(44*ratio.denominator)**2
    assert gap == 2377
    assert 0 < 2 - ratio**2 and 9*10//2 - 1 == 44
    print(f"Double cap = 1 - ({ratio})/sqrt(2) < 1/45. Integer margin = {gap}.")
    # Substitute s = 1-r in 72 * integral_{1/2}^1 r(1-r)^7 dr.
    h_cap = 72*(Fraction(1, 8*2**8) - Fraction(1, 9*2**9))
    assert h_cap == Fraction(5, 256) < Fraction(1, 51)
    assert 5 + 4*comb(5, 2) - 1 == 44
    print(f"Quaternionic cap = {h_cap}. 51 times this bound = {51*h_cap}.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def add(x, c, y, q):
    return tuple((a+c*b) % q for a, b in zip(x, y))


def unit(i):
    return tuple(int(i == j) for j in range(1, 10))


def plane(p, depth):
    q = p**depth
    if p == 2:
        # Lift a simple root to all requested digits.
        s = 0
        for j in range(depth):
            s += ((1+s+2*s*s) >> j & 1) << j
        r = 1+4*s
        assert (r*r+7) % q == 0
        u = (r, 1, 1, 1, 2, 0, 0, 0, 0)
        inv = pow(r+2, -1, q)
        v = add(tuple(inv*t for t in add(unit(1), 1, unit(5), q)), -inv*inv, u, q)
        z = (0, 1, 1, -2, 0, 1, r, 0, 0)
        assert dot(z, z) % q == dot(z, u) % q == dot(z, v) % q == 0
        assert dot(z, unit(6)) == 1 and u[5] == v[5] == 0
        # Check equidistribution in one direction of the dyadic lift.
        for k in range(1, min(10, depth)+1):
            assert len({(t+2*t*t) % 2**k for t in range(2**k)}) == 2**k
    else:
        a, b = next((a, b) for a in range(1, p) for b in range(p)
                    if (a*a+b*b+1) % p == 0)
        for j in range(1, depth):
            a += (-(a*a+b*b+1)//p**j * pow(2*a, -1, p) % p)*p**j
        u = (a, b, 1, 0, 0, 0, 0, 0, 0)
        v = add(unit(3), -pow(2, -1, q), u, q)
        # In the basis (-b,a,0,...), e4,...,e9, the form has signs -++++++.
        counts = [1]+[0]*(p-1)
        for sign in [-1]+[1]*6:
            counts = [sum(counts[(i-sign*t*t) % p] for t in range(p))
                      for i in range(p)]
        assert counts[0] - 1 == p**6 - 1
    assert dot(u, u) % q == dot(v, v) % q == 0 and dot(u, v) % q == 1
    return u, v


def check_chart(p, depth):
    q = p**depth
    u, v = plane(p, depth)
    rng = Random(q)

    def parameter():
        x = tuple(rng.randrange(q) for _ in range(9))
        b = add(add(x, -dot(x, v), u, q), -dot(x, u), v, q)
        assert dot(b, u) % q == dot(b, v) % q == 0
        return b

    def psi(b):
        return add(add(u, 2, b, q), -2*dot(b, b), v, q)

    for _ in range(200):
        b, c = parameter(), parameter()
        x, y = psi(b), psi(c)
        diff = add(b, -1, c, q)
        assert dot(x, v) % q == 1 and dot(x, x) % q == 0
        assert (dot(x, y)+2*dot(diff, diff)) % q == 0


def hmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def conjugate(x):
    return (x[0], -x[1], -x[2], -x[3])


def hermitian(x, y):
    return tuple(map(sum, zip(*(hmul(conjugate(a), b) for a, b in zip(x, y)))))


def check_quaternions(p, depth):
    q = p**depth
    u, v = plane(p, depth)
    u, v = u[:5], v[:5]
    rng = Random(10000+q)

    def vector(n):
        return tuple(rng.randrange(q) for _ in range(n))

    def sample():
        columns = []
        for _ in range(4):
            a = vector(5)
            columns.append(add(add(a, -dot(a, v), u, q), -dot(a, u), v, q))
        z = tuple(zip(*columns))
        t = (0, *vector(3))
        norm = sum(dot(a, a) for a in z)
        x = [add(add((a, 0, 0, 0), 2, b, q), c, (-2*norm, *t[1:]), q)
             for a, b, c in zip(u, z, v)]
        return x, z, t

    for _ in range(100):
        x, z, t = sample()
        y, w, b = sample()
        lhs = hermitian(x, y)
        diff = [add(a, -1, c, q) for a, c in zip(z, w)]
        cross = hermitian(z, w)
        rhs = (-2*sum(dot(a, a) for a in diff),
               *(b[i]-t[i]+4*cross[i] for i in range(1, 4)))
        assert all((a-c) % q == 0 for a, c in zip(lhs, rhs))
        assert hermitian(x, x)[0] % q == 0
        a, c, theta = vector(4), vector(4), vector(4)
        assert dot(theta, hmul(conjugate(a), c)) == dot(hmul(a, theta), c)
        rotated = hermitian([hmul(i, a) for i in x], [hmul(i, c) for i in y])
        assert rotated == hmul(hmul(conjugate(a), lhs), c)


def rational_rank(rows):
    """Eliminate over the rationals, with one row for each pivot."""
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j, a in enumerate(v):
            if a == 0:
                continue
            if j not in pivots:
                pivots[j] = [x/a for x in v]
                break
            v[:] = [x-a*y for x, y in zip(v, pivots[j])]
    return len(pivots)


def check_matrix():
    """Check the signed construction for u=2, t=1 and every binary form."""
    symbols = range(4)
    for mask in range(16):
        def sign(v, a):
            # The four bits of mask specify the entries of the binary form.
            parity = sum(((mask >> (2*i+j)) & 1) * ((v >> i) & 1) * ((a >> j) & 1)
                         for i in range(2) for j in range(2))
            return (-1)**parity

        rank = 0
        for i in (1, 2, 3):
            for j in (1, 2, 3):
                # Form the (i,j) block of the Kronecker sum from matrix units.
                block = [[0]*16 for _ in range(16)]
                gram = [[0]*16 for _ in range(16)]
                for v in (0, i):
                    for w in (0, j):
                        for a in symbols:
                            for b in symbols:
                                x = 4*(v ^ a) + (w ^ a)
                                y = 4*(v ^ b) + (w ^ b)
                                block[x][y] += sign(v, a)*sign(v, b)*sign(w, a)*sign(w, b)
                                z = v ^ w
                                x = 4*(z ^ a) + a
                                y = 4*(z ^ b) + b
                                gram[x][y] += sign(z, a)*sign(z, b)
                assert block == gram
                size = rational_rank(block)
                assert size == (2 if i == j else 4)
                rank += size
        assert rank == 4*3**2 - 2*3 == 30
    print("Matrix kernel has rank 30 for all 16 binary forms with u=2 and t=1.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_cap()
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        check_chart(p, 20 if p == 2 else 6)
        check_quaternions(p, 20 if p == 2 else 6)
    print("Local checks passed at all primes through 31 "
          "(2,200 real and 1,100 quaternionic sample pairs).")
    check_matrix()
