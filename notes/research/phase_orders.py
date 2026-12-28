#!/usr/bin/env python3
"""Full seven-phase alphabets. No floating-point arithmetic or third-party packages."""

from bisect import bisect_left
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import factorial

from phase7 import atan_partial


S = 10**15
P = 3141592653589793
ERROR = 500
LOW_OVERLAP = 7*93*S // 100000
EXCEPTIONS = (2, 3, 4, 5, 8, 9, 11, 15, 16, 17, 19, 22, 25, 29, 31)


def constants():
    lo = 16*atan_partial(5, 13) - 4*atan_partial(239, 4)
    hi = 16*atan_partial(5, 12) - 4*atan_partial(239, 3)
    if not P < S*lo < S*hi < P+1:
        raise ArithmeticError("Machin bounds")
    if not 2*(1+sum(range(1, 13))+S*Fraction(22, 7)**26/factorial(26)) < ERROR:
        raise ArithmeticError("cosine error")
    t = Fraction(314, 100)*1199/(1200*7)
    if not (t - t**3/6 > Fraction(42, 100)
            and Fraction(22, 7)/(7*1200*Fraction(42, 100)) < Fraction(93, 100000)):
        raise ArithmeticError("large orders")


def twice_cos(n, i):
    """Approximate 2S cos(2πi/n), absolute error < ERROR."""
    if not 0 <= 2*i <= n:
        raise ValueError("outside half-circle")
    a, b = (2*i*P)**2, (n*S)**2
    term = total = S
    for j in range(1, 13):
        term = term*a // (b*(2*j-1)*(2*j))
        total += (-1)**j*term
    return 2*total


def small_overlap(n):
    # Search for exponent words (0, ±i, ±j, ±k).
    c = [-twice_cos(n, i) for i in range(n//2+1)]
    if c != sorted(c):
        raise ArithmeticError("order of cosine table")
    for i, a in enumerate(c):
        for j in range(i, len(c)):
            target = S - a - c[j]
            u = bisect_left(c, target, j)
            for k in (u-1, u):
                if j <= k < len(c) and abs(target-c[k])+3*ERROR < LOW_OVERLAP:
                    return i, j, k
            if u == j:
                break
    return None


def possible_contacts(n):
    """Superset of all sorted minimizing exponent patterns up to rotation."""
    c = [twice_cos(n, min(i, n-i)) for i in range(n)]
    margin = 21*ERROR
    best = 50*S
    candidates = []
    for t in combinations_with_replacement(range(n), 6):
        a, b, d, e, f, g = t
        if n-g < max(a, b-a, d-b, e-d, f-e, g-f):
            continue  # reserve a largest circular gap for the last step
        word = (0,) + t
        value = 7*S + sum(c[u-v] for i, u in enumerate(word) for v in word[:i])
        if value < best:
            best = value
        if value <= best + 2*margin:
            candidates.append((value, word))
    if not 0 < best-margin or best+margin >= 49*S:
        raise ArithmeticError(f"uncertified minimum for {n}")
    return [w for m, w in candidates if m <= best + 2*margin]


def greedy(words, modulus, k):
    """First-fit on a quotient of the projective exponent group."""
    forbidden = {tuple((x-a) % modulus for x in b)
                 for word in words
                 for a, *b in permutations(word, k+1)}
    if (0,)*k in forbidden or any(tuple(-i % modulus for i in t) not in forbidden
                                  for t in forbidden):
        raise ArithmeticError("loop or missing reverse difference")
    colors = {}
    for x in product(range(modulus), repeat=k):
        seen = {colors.get(tuple((u-v) % modulus for u, v in zip(x, t)))
                for t in forbidden}
        color = 0
        while color in seen:
            color += 1
        colors[x] = color
    return 1+max(colors.values())


def gaussian_colors():
    # Low digit first. Seventh coordinate zero. See phase_orders.md for credit.
    centers = (1260, 3717, 3507, 3428, 1327, 1425, 1971, 1549, 3679, 4088,
               1792, 3546, 1892, 1525, 3287, 2010, 3922, 1917, 1157, 1703,
               3643, 1556, 3184, 1416, 3915, 4065, 1350, 3820, 3618, 3242,
               3278, 3453, 1083, 3996, 1058, 1641, 1731, 3328, 3894, 1726,
               3097, 1119)
    steps = [w for w in product(range(4), repeat=7)
             if sum(min(t, 4-t) for t in w) <= 2]
    covered = set()
    for code in centers:
        center = tuple((code // 4**i) % 4 for i in range(6))
        for shift in (0, 1):
            for w in steps:
                covered.add(tuple((a + w[i] - w[6] + shift*(i == 5)) % 4
                                  for i, a in enumerate(center)))
    if len(covered) != 4**6:
        raise ArithmeticError("missing Gaussian phases")
    return len(centers)


def certify_exception(n):
    words = possible_contacts(n)
    if not words:
        raise ArithmeticError("empty list")
    if n == 4:
        colors = gaussian_colors()
    elif n in (8, 16, 22):
        k = max(max(sum(i % 2 == j for i in word) for j in range(2)) for word in words)
        colors = 2**k
    elif n in (17, 25, 29, 31):
        if any(len(set(word)) < 7 for word in words):
            raise ArithmeticError("repeated phase")
        colors = n
    else:
        m, k = {2:(2, 6), 3:(3, 3), 5:(5, 3), 9:(3, 6),
                11:(11, 2), 15:(3, 3), 19:(19, 2)}[n]
        if n % m:
            raise ArithmeticError("invalid quotient")
        colors = greedy(words, m, k)
    if colors > (16 if n == 2 else 42):
        raise ArithmeticError(f"too many colors for {n}")
    print(f"{n:2d}  {len(words):2d} patterns, {colors} colors")


def certify():
    constants()
    missing = tuple(n for n in range(2, 1200) if small_overlap(n) is None)
    if missing != EXCEPTIONS:
        raise ArithmeticError(f"unexpected list {missing}")
    for n in missing:
        certify_exception(n)
    print("All 1,198 orders below 1,200 checked. Larger orders use the geometric sum.")


if __name__ == "__main__":
    certify()
