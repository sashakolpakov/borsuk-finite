"""Integer and rational certificates for the rational point count in dimension 44.

Run with Python 3.10 or later. The proof's analytic estimates are inputs
to this check. No loop over the theorem-sized set is needed.
"""

import json
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, prod
from pathlib import Path

if __package__:
    from .explicit44 import _local, dot, residues, vectors
else:
    from explicit44 import _local, dot, residues, vectors


def check(statement):
    if not statement:
        raise ArithmeticError("point count certificate failed")


def mobius(d):
    result = 1
    for p in range(2, isqrt(d) + 1):
        if d % p == 0:
            if d % (p * p) == 0:
                return 0
            d //= p
            result = -result
    return result if d == 1 else -result


def height_count(data, height):
    """Theta coefficient and Möbius sum for the height sieve at small heights."""
    modulus, u, v = data
    upper = height**2
    total = 0
    for d in range(1, height + 1):
        mu = mobius(d)
        if mu == 0 or gcd(d, modulus) != 1:
            continue
        table = {(0, 0): 1}
        for parity, linear in zip(u, v, strict=True):
            updated = defaultdict(int)
            for a in range(-height, height + 1):
                if a % d or (a - parity) % 2:
                    continue
                for (norm, value), count in table.items():
                    if norm + a * a <= upper:
                        updated[norm + a * a, (value + a * linear) % modulus] += count
            table = updated
        total += mu * sum(
            c
            for (norm, value), c in table.items()
            if value == 1 and norm % (2 * modulus) == 0 and 4 * norm >= upper
        )
    return total


def prime_power(p):
    r = p
    while r * p <= 10**11:
        r *= p
    check(r <= 10**11 < r * p)
    return r


def primes_through_3000():
    return [p for p in range(2, 3001) if all(p % d for d in range(2, isqrt(p) + 1))]


def theorem_sieve():
    """Return the actual M, u, v for the projector height set, using integer CRT."""
    modulus, values = 1, [0] * 18
    for p in primes_through_3000():
        prime_part = prime_power(p) ** 32
        k, power = 0, 1
        while power < prime_part:
            power *= p
            k += 1
        left, right = _local(p, k)
        inv = pow(modulus, -1, prime_part)
        values = [
            x + modulus * ((t - x % prime_part) * inv % prime_part)
            for x, t in zip(values, left + right, strict=True)
        ]
        modulus *= prime_part
    u, v = tuple(values[:9]), tuple(values[9:])
    check(dot(u, u) % (2 * modulus) == 0 and dot(v, v) % (2 * modulus) == 0)
    check(dot(u, v) % modulus == 1 and u[0] % 2 == 1)
    return modulus, u, v


def sieve_record():
    modulus, u, v = theorem_sieve()
    return {
        "format": "Unsigned hexadecimal coefficients, coordinates in order 1 through 9",
        "height_power_of_10": 4_000_000,
        "subset_size_power_of_10": 16_000_000,
        "M": hex(modulus),
        "u": list(map(hex, u)),
        "v": list(map(hex, v)),
    }


def check_sieve():
    data = json.loads(Path(__file__).with_name("sieve44.json").read_text())
    check(data == sieve_record())
    print("All 430 local factors and the full M, u, v agree with sieve44.json.")


def pi_bounds():
    # Machin's identity and the alternating bounds for arctan(1/q).
    def partial(q, n):
        return sum(F((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(n))

    return (
        16 * partial(5, 32) - 4 * partial(239, 33),
        16 * partial(5, 33) - 4 * partial(239, 32),
    )


def check_cardinality():
    primes = primes_through_3000()
    check(len(primes) == 430)
    J = prod(prime_power(p) for p in primes)
    check(2**36 <= J and 11 * len(primes) * 32 <= 160000)
    check(11 * len(primes) * 15 <= 72000)
    lo, hi = pi_bounds()
    # V is the volume of the 9-dimensional annulus.
    vlow = F(32 * 511, 945 * 512) * lo**4
    vhigh = F(32 * 511, 945 * 512) * hi**4
    check(3 < vlow < vhigh < 4)
    # N/M >= 10^3840000. A much weaker bound suffices for both tails.
    ratio_exponent = 4_000_000 - 160_000
    check(8 * ratio_exponent - 320000 - 40 > 12 and 3**9 * 128 * 2**8 < 8 * 10**12)
    check(ratio_exponent > 44)
    error = F(3**9, 8 * 3000**8) + F(1, 10**36)
    check(error < F("4e-25"))
    # n/10^35732398 and the m-th root of the ordered count at this scale.
    # (1-10^-1000)^(1/m)*(1-m/n) > 1-10^-40.
    factor = F(10**267602, 128 * J**64)
    lower = (1 - F(1, 10**40)) * (vlow - error) * factor
    upper = (vhigh + error) * factor
    first = 727494685888868408272862
    check(F(first, 10**23) < lower < upper < F(first + 1, 10**23))
    check(9 * 4_000_000 - 267602 == 35_732_398)
    print("The height set has 35,732,399 decimal digits in its cardinality.")
    print(
        "Its cardinality and the m-th root of the ordered count both start with", first
    )


def check_truncation():
    w, eps = F(502, 1000), F(1, 10**6)
    c = [eps + (1 - eps) * w ** (16 - i) for i in range(17)]
    check(c[0] < F("0.000017266") and c[-1] == 1)
    check(all(c[i] == eps + (c[i + 1] - eps) * w for i in range(16)))
    check(all(c[i + 1] <= F("0.000034") * 2**i for i in range(16)))
    # s_i^(-1) has the form 10^a 3^b. All side lengths divide their parents.
    a, b = 5, 0
    check(3**100 < 10**48)
    for i in range(16):
        a, b = a + 4, b + i
        check(a >= 9 and 100 * a + 48 * b <= 95000000)
        a, b = 15 + 2 * a, 2 * b
    # Since 2 r_(i+1)/r_i <= 2*10^-28, sum 2^i r_i < 1.001 r0.
    check(1000 * 10**28 < 1001 * (10**28 - 2))
    e = F("0.000034") * (F(3500, 3) * F("1.001e-5") + 19 * F("1e-4") * 3)
    check(e < F("6.5e-7"))
    alpha = F("0.022203905")
    check(177**2 > 2 * 128**2 * (1 - alpha) ** 2)
    c0 = F("0.000017266")
    check(
        c0 * (1 + F(3500, 3) * F("1e-5")) + (1 - c0) * (alpha + F("2e-7")) + F("6.5e-7")
        < F(1, 45) - F("2e-7")
    )
    # Marginal balance, fine-grid smoothing and principal lower bound.
    check(4 * F(".19") ** 4 > F(".005"))
    check(F(10, 3) * 16 * F(".101") ** 5 / 5 < F(".00012"))
    check(F(".00012") + 240000 * F("1e-9") < F(".001"))
    check(2 * w - 1 - F(".001") >= F(".003"))
    check(F(".005") * F(".003") * 3 * eps**2 - 4000 * F("1e-15") * eps >= F("4e-17"))


def check_arcs_and_selection():
    # Upper bounds on decimal exponents, without forming large powers.
    N, M, R, S, T = 4000000, 160000, 72000, 950000, 680000
    check(T + S + 2 < N)
    check(M + T + 3 < N - S)
    check(2 * M < T)
    check(2 * (24 + 2 * M + 5 * R + S) - 5 * T < -60)
    check(4 + 5 * S + 2 * M + 4 * T - 2 * N < -30)
    check(2 * (4 + 5 * R) - 3 * T < -60)
    check(24 + 2 * M + 3 * S - N < -35)
    # Outside odd denominators and small-prime tail.
    check((2 * 10**9) ** 2 == 160 / F("4e-17"))
    check((2 * 10**9) ** 2 < (5 * F(".82")) ** 2 * 2999**5)
    check(80 * 128 * (F(2, 3 * 2 ** (36 * 32 * 3 // 2)) + F(860, 10**27)) < F("1e-19"))
    check(F(".18") * F("4e-17") / 2 - F("1e-19") - F("1e-25") > F("1e-18"))
    check(2 * F("1e-7") * 3 > 4 * 3**9 * F("1e-12"))
    n, m = 35500000, 16000000
    check(9 * N - 2 * M - 3 > n and 33 + 2 * N + 5 * R + 8 * S < m - 20)
    # Full-ball estimate for the ordered bipartite configurations.
    check(2 * 5**9 < 2**22 and 9**7 < 2**23)
    check(10 * (7 * 6 // 2) + 22 * 7 == 364)
    check(364 + 23 * 10 == 594)
    check(36 * 2**(2 * 594) < 2**1200 < 10**400)
    check(400 + 90 * N + 20 * (m - n) < -2000)
    q = F(1, 45)
    check((q - F("1e-7")) / (1 - F("1e-20")) < q - F("9e-8"))
    check(F("9e-8") - F("1e-20") > F("5e-8"))
    check(F("5e-8") * F("1e-8") - F("1e-16") >= F("4e-16"))
    # log 10 < 2.4 by the exponential series.
    check(sum(F(12, 5) ** j / prod(range(1, j + 1)) for j in range(9)) > 10)
    check((1 + 20 * F(12, 5)) * F("1e-20") < F("5e-19"))
    check((F("4e-16") - F("5e-19")) * 10**21 > 2000 * F(12, 5) and m >= 21)


if __name__ == "__main__":
    check_sieve()
    check_cardinality()
    check_truncation()
    check_arcs_and_selection()
    data = residues(3, 1)
    coefficient = height_count(data, 9)
    check(coefficient == 20606 == sum(1 for _ in vectors(3, 1, 9)))
    print("Toy theta coefficient and direct generator agree on", coefficient, "lines.")
    print(
        "Numerical estimates passed. The full configuration count is bounded in the proof."
    )
