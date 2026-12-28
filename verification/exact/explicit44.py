"""Exact rational 44-coordinate images of a ball and a sieved annulus.

The large height is a symbolic expression. Only toy runs evaluate the
factorial modulus or enumerate points. No color bound is inferred from
those runs.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, islice
from math import factorial, gcd, isqrt

THEOREM_PARAMETERS = ("10^20", "10^20", "10^(10^(10^21))")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def ball_vectors(N):
    """Yield one primitive representative of each line of length at most N.

    The first nonzero coordinate is positive. No sieve is used.
    """
    if type(N) is not int or N < 1:
        raise ValueError("N must be a positive integer")

    def extend(prefix, remaining, content):
        if len(prefix) == 9:
            if content == 1:
                yield prefix
            return
        bound = isqrt(remaining)
        for a in range(-bound if content else 0, bound + 1):
            yield from extend(prefix + (a,), remaining - a * a, gcd(content, a))

    yield from extend((), N * N, 0)


def ball_points(N):
    """Yield the distinct points of the unsieved construction at height N."""
    return map(project, ball_vectors(N))


def _odd_pair(p, exponent):
    # First take the least pair modulo p, then the least compatible
    # pair of new digits in lexicographic order at each precision.
    squares = {}
    for b in range((p + 1) // 2):
        squares[b * b % p] = b
    for a in range((p + 1) // 2):
        if (-1 - a * a) % p in squares:
            b = squares[(-1 - a * a) % p]
            break
    modulus = p
    inv = pow(2 * (b or a), -1, p)
    for _ in range(1, exponent):
        correction = -((1 + a * a + b * b) // modulus) * inv % p
        if b:
            b += correction * modulus
        else:
            a += correction * modulus
        modulus *= p
    return a, b


def _local(p, exponent):
    modulus = p**exponent
    if p == 2:
        # s is the unique compatible root, beginning with 1 modulo 2.
        s = 1
        for i in range(1, exponent):
            bit = ((1 + s + 2 * s * s) >> i) & 1
            s += bit << i
        r = (1 + 4 * s) % modulus
        u = (r, 1, 1, 1, 2, 0, 0, 0, 0)
        inv = pow(r + 2, -1, modulus)
        v = tuple(
            ((i in (0, 4)) * inv - a * inv * inv) % modulus for i, a in enumerate(u)
        )
    else:
        a, b = _odd_pair(p, exponent)
        u = (a, b, 1, 0, 0, 0, 0, 0, 0)
        v = tuple(
            ((i == 2) - a * ((modulus + 1) // 2)) % modulus for i, a in enumerate(u)
        )
    return u, v


def residues(H, L):
    """Return M, u, v modulo M for the finite congruence recipe."""
    if not (type(H) is int and H >= 3 and type(L) is int and L >= 1):
        raise ValueError("H and L must be integers with H >= 3 and L >= 1")
    # Compute the CRT sum without enumerating the M^9 ambient residues.
    M = factorial(H) ** (2 * L)
    uv = [0] * 18
    prime = bytearray([1]) * (H + 1)
    for p in range(2, H + 1):
        if not prime[p]:
            continue
        for j in range(p * p, H + 1, p):
            prime[j] = 0
        q, valuation = H, 0
        while q:
            q //= p
            valuation += q
        e = 2 * L * valuation
        modulus = p**e
        c = M // modulus
        c *= pow(c, -1, modulus)
        u, v = _local(p, e)
        for i, a in enumerate(u + v):
            uv[i] += a * c
    uv = tuple(a % M for a in uv)
    return M, uv[:9], uv[9:]


def admissible(x, data):
    """Test only the three congruences, leaving height and content separate."""
    M, u, v = data
    return (
        dot(x, v) % M == 1
        and all((a - b) % 2 == 0 for a, b in zip(x, u, strict=True))
        and dot(x, x) % (2 * M) == 0
    )


def _chart(x, data):
    # Project onto the orthogonal complement and divide by two.
    # The result need only be known modulo M/2.
    M, u, v = data
    a, e = dot(x, v), dot(x, u)
    z = tuple((t - a * i - e * j) % M for t, i, j in zip(x, u, v))
    if any(t % 2 for t in z):
        return None
    b = tuple(t // 2 for t in z)
    if dot(b, u) % (M // 2) or dot(b, v) % (M // 2):
        return None
    return b if _psi(b, data) == tuple(t % M for t in x) else None


def _psi(b, data):
    M, u, v = data
    norm = dot(b, b)
    return tuple((i + 2 * t - 2 * norm * j) % M for i, t, j in zip(u, b, v))


def vectors(H, L, N):
    """Yield primitive vectors meeting the annulus and congruence tests."""
    if type(N) is not int or N < 1:
        raise ValueError("N must be a positive integer")
    M, u, v = residues(H, L)
    upper, lower = N * N, (N * N + 3) // 4
    if ((lower + 2 * M - 1) // (2 * M)) * 2 * M > upper:
        return
    # v[2] is always a unit. The last four entries of v are zero.
    inv = pow(v[2], -1, M)
    x = [0] * 9
    order = (0, 1, 3, 4, 2, 5, 6, 7)

    def generate(k, norm, linear):
        if k == len(order):
            # Only one coordinate remains. Try the possible norm shells
            # or the admissible parity, whichever has fewer candidates.
            start = (max(lower, norm) + 2 * M - 1) // (2 * M)
            end = upper // (2 * M)
            bound = isqrt(upper - norm)
            if end - start + 1 <= bound // 2 + 1:
                diffs = (2 * M * j - norm for j in range(start, end + 1))
                values = (a for t in diffs if (a := isqrt(t)) ** 2 == t)
            else:
                values = range(0, bound + 1, 2)
            for a in values:
                total = norm + a * a
                if a % 2 or total < lower or total % (2 * M):
                    continue
                x[8] = a
                if gcd(*x) == 1:
                    yield tuple(x)
                    if a:
                        x[8] = -a
                        yield tuple(x)
            return
        i = order[k]
        bound = isqrt(upper - norm)
        if i == 2:
            step, residue = M, (1 - linear) * inv % M
            if (residue - u[i]) % 2:
                return
        else:
            step, residue = 2, u[i] % 2
        first = (residue + bound) % step - bound
        for a in range(first, bound + 1, step):
            x[i] = a
            yield from generate(k + 1, norm + a * a, linear + a * v[i])

    yield from generate(0, 0, 0)


def project(x):
    """Map a nonzero nine-vector of integers to 44 rational coordinates."""
    if len(x) != 9:
        raise ValueError("expected nine coordinates")
    q = dot(x, x)
    d = [Fraction(a * a, q) - Fraction(1, 9) for a in x]
    w = (-2,) + (1,) * 8
    correction = dot(w, d) / 6
    result = [d[i] - w[i] * correction for i in range(1, 9)]
    entries = (Fraction(x[i] * x[j], q) for i, j in combinations(range(9), 2))
    for a, b in zip(entries, entries, strict=True):
        result.extend((a + b, a - b))
    return tuple(result)


def points(H, L, N):
    """Yield the projector images in the order of vectors(H, L, N)."""
    return map(project, vectors(H, L, N))


def _check(test):
    if not test:
        raise ArithmeticError("explicit construction check failed")


def check_estimates():
    """Check the numerical slack in the two proofs with rational arithmetic.

    These calculations check constants. They do not implement the analytic
    arguments or evaluate the height or its modulus.
    """
    F = Fraction
    H = L = 10**20
    # log10 X <= 40*10^40 + 10 + 60*8^L. Bound 8^L by 10^L.
    _check(40 * 10**40 + 10 < 10**50 and L > 50 and L + 4 < 10**21)
    # Every real scale has s <= u. The next width is 10^80 times s^8.
    u = F(1, 10**70)
    _check(10**80 * u**2 < 1)
    # With X >= 1/u, N/M >= X^99 and rho^(-1) <= 128 X^2.
    _check(3**9 * (F(1, H**8) + 128 * 2**8 * u**790) / 8 < F("1e-12"))
    _check(500 * (2 * u**83 + 2 * u**99) < F("1e-12"))
    loss = (500 * 7 * F("1e-60") + 512 * 18 * F("1e-10") + F(128 * 10**5, L)) / 3
    _check(loss + F("1e-6") + F("1e-7") < F("4e-6"))
    _check(177**2 > 2 * 128**2 * (1 - F(1, 45) + F("1e-5")) ** 2)
    # All incidence estimates here are divided by s^17.
    _check(2 * F(3, 4) ** 16 > F("1e-2"))
    _check(1600 * u + 8 * u**2 < F("1e-18"))
    low = (F("1e-2") - 30 * F("1e-5")) * (F("1e-6") / 2) ** 2
    _check((low - F("1e-18")) / 2 > F("1e-15"))
    _check(14 * 64 <= 30**2)
    _check(20 * 30**9 * 128 * u**17 + 500 * u**2 + 8 * u**7 < F("1e-30"))
    _check(60 * 2**17 * 128 * F(2, 3 * H * isqrt(H)) < F("1e-20"))
    _check(F("1e-15") - F("1e-20") > F("1e-30"))

    # Probability bounds in the distinct-line count, using pi > 3.1415.
    t, pi_lower = F(3999, 8000), F("3.1415")
    r = 1 - 2 * t
    a, b, c = F("0.0222280834"), F("8.741e-18"), F("7.35e-7")
    k = F(35, 16) * (1 - t + 3 * t**2 / 5 - t**3 / 7)
    _check(k > 0 and k * k * t < (1 - a) ** 2)
    _check(4 * r**9 < (b * 9 * pi_lower * t) ** 2)
    _check(49 * (1 - t) ** 5 * r**3 < (c * 3 * pi_lower) ** 2 * t)
    margin = 2 * (a - c - F(1, 45))
    _check(margin > 0 and margin**8 > b**8 * (62 * 10**12) ** 7)


def self_test():
    check_estimates()
    # At height two, the supports have size one through four, with all
    # nonzero entries equal to ±1. The sign of the first one is fixed.
    small = list(ball_vectors(2))
    _check(len(set(small)) == len(small) == 9 + 2 * 36 + 4 * 84 + 8 * 126)
    _check(
        all(
            0 < dot(x, x) <= 4 and gcd(*x) == 1 and next(t for t in x if t) > 0
            for x in small
        )
    )
    _check(len(set(ball_points(2))) == len(small))
    previous = None
    for H, L in [(3, 1), (4, 2), (7, 1), (13, 2)]:
        data = residues(H, L)
        M, u, v = data
        _check(dot(u, u) % (2 * M) == dot(v, v) % (2 * M) == 0)
        _check(dot(u, v) % M == 1 and gcd(v[2], M) == 1)
        if previous:
            m, a, b = previous
            m = gcd(m, M)
            _check(all((i - j) % m == 0 for i, j in zip(a + b, u + v)))
        previous = data
        for k in range(25):
            y = tuple((k + 3 * i) ** 3 - i * i * k for i in range(9))
            b = tuple(
                (t - dot(y, v) * a - dot(y, u) * c) % (M // 2)
                for t, a, c in zip(y, u, v)
            )
            x = _psi(b, data)
            _check(_chart(x, data) == b and admissible(x, data))
            # Using M in place of 2M on the norm would accept this vector.
            wrong = tuple(a + (M // 2) * c for a, c in zip(x, v))
            _check(dot(wrong, wrong) % (2 * M) == M)
            _check(not admissible(wrong, data) and _chart(wrong, data) is None)
            for z in (y, tuple(-a for a in x), tuple(a - M for a in x)):
                _check(admissible(z, data) == (_chart(z, data) is not None))
    data = residues(3, 1)
    toy = set(vectors(3, 1, 9))
    _check(len(toy) == 20606)
    for x in toy:
        _check(admissible(x, data) and gcd(*x) == 1 and dot(x, x) == 72)
    a = (-7, -3, 1, -3, -2, 0, 0, 0, 0)
    b = (-3, -1, -5, 5, 2, -2, -2, 0, 0)
    _check(a in toy and b in toy and dot(a, b) == 0)
    sample = [a, b] + sorted(toy)[:12]
    sample += [tuple(int(i == j) for i in range(9)) for j in range(9)]
    for x, y in combinations(sample, 2):
        a, b = project(x), project(y)
        _check(len(a) == 44 and dot(a, a) == Fraction(8, 9))
        _check(
            sum((u - v) ** 2 for u, v in zip(a, b))
            == 2 - Fraction(2 * dot(x, y) ** 2, dot(x, x) * dot(y, y))
        )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--ball", type=int, metavar="N")
    mode.add_argument("--toy", type=int, nargs=3, metavar=("H", "L", "N"))
    parser.add_argument("--limit", type=int, default=3)
    args = parser.parse_args()
    if args.test:
        self_test()
        print("The numerical bounds, two generators and exact distance checks passed.")
    if args.toy or args.ball is not None:
        sample = vectors(*args.toy) if args.toy else ball_vectors(args.ball)
        for x in islice(sample, args.limit):
            print(x)
            print(" ".join(map(str, project(x))))
    elif not args.test:
        print("H = {}, L = {}, N = {}".format(*THEOREM_PARAMETERS))
