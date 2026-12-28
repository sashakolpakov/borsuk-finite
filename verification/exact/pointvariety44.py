"""Exact toy analogue of the point count on the rational configuration variety.

This checks a small Boolean quotient against directly enumerated rational
projector configurations. It does not count the giant set in the theorem.
Run python3 -B verification/exact/pointvariety44.py for the self-test.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd

if __package__:
    from .explicit44 import ball_vectors, dot, project
else:
    from explicit44 import ball_vectors, dot, project


def _vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _independent(graph, mask, k):
    """Monomial supports of [u^k] I(mask,u) by deletion at one vertex."""
    if k == 0:
        yield 0
    elif mask.bit_count() >= k:
        bit = mask & -mask
        rest = mask ^ bit
        yield from _independent(graph, rest, k)
        off = rest & ~graph[bit.bit_length() - 1]
        for support in _independent(graph, off, k - 1):
            yield bit | support


def _bicliques(graph, t):
    """Supports in sum_S z_S e_t(z on the common neighbors of S)."""
    full = (1 << len(graph)) - 1
    for left in combinations(range(len(graph)), t):
        common = full
        for i in left:
            common &= graph[i]
        s = sum(1 << i for i in left)
        for right in combinations(_vertices(common), t):
            yield s | sum(1 << j for j in right)


def _trace(n, m, forbidden):
    """Trace of multiplication by the idempotent prod_S (1-z_S).

    Work over Q modulo z_i^2=z_i and sum_i z_i=m. The independent-set
    and biclique equations have nonnegative coefficients. Each vanishes
    on a Boolean assignment precisely when every monomial in it vanishes.
    Duplicate supports do not affect the idempotent.
    """
    terms = {0: 1}
    for s in sorted(forbidden):
        # z_A z_S = z_(A union S). Supports larger than m vanish.
        for a, coeff in tuple(terms.items()):
            union = a | s
            if union.bit_count() <= m:
                value = terms.get(union, 0) - coeff
                if value:
                    terms[union] = value
                else:
                    terms.pop(union, None)
    # In the point basis z_A fixes the m-sets containing A.
    return sum(c * comb(n - a.bit_count(), m - a.bit_count()) for a, c in terms.items())


def counts(lines, m, k, t):
    """Counts keyed by (contains an independent k-set, contains K_{t,t})."""
    n = len(lines)
    if not (0 <= m <= n and k >= 1 and t >= 1):
        raise ValueError("invalid sample or obstruction size")
    graph = [sum(1 << j for j, y in enumerate(lines) if dot(x, y) == 0) for x in lines]
    independent = set(_independent(graph, (1 << n) - 1, k)) if k <= m else set()
    bicliques = set(_bicliques(graph, t)) if 2 * t <= m else set()
    no_i = _trace(n, m, independent)
    no_b = _trace(n, m, bicliques)
    good = _trace(n, m, independent | bicliques)
    return {
        (False, False): good,
        (True, False): no_b - good,
        (False, True): no_i - good,
        (True, True): comb(n, m) - no_i - no_b + good,
    }


def _check(condition):
    if not condition:
        raise ArithmeticError("toy count mismatch")


def self_test():
    lines = [x for x in ball_vectors(2) if not any(x[4:]) and dot(x, x) <= 2]
    m, k, t = 6, 3, 2
    result = counts(lines, m, k, t)

    # Independent check using exact distances in the rational 44-space.
    points = [project(x) for x in lines]
    _check(len(lines) == len(set(points)) == 16)
    for x, p in zip(lines, points):
        _check(gcd(*x) == 1 and len(p) == 44 and dot(p, p) == Fraction(8, 9))
    edges = set()
    for i, j in combinations(range(len(lines)), 2):
        x, y = lines[i], lines[j]
        d2 = sum((a - b) ** 2 for a, b in zip(points[i], points[j]))
        _check(d2 == 2 - Fraction(2 * dot(x, y) ** 2, dot(x, x) * dot(y, y)))
        if d2 == 2:
            edges.update(((i, j), (j, i)))
    direct = Counter()
    for sample in combinations(range(len(lines)), m):
        has_i = any(
            edges.isdisjoint(combinations(s, 2)) for s in combinations(sample, k)
        )
        has_b = any(
            all((i, j) in edges for i in a for j in b)
            for a in combinations(sample, t)
            for b in combinations(set(sample).difference(a), t)
        )
        direct[has_i, has_b] += 1
    _check(
        result
        == direct
        == {
            (False, False): 108,
            (True, False): 4316,
            (False, True): 432,
            (True, True): 3152,
        }
    )
    good = result[False, False]
    print(f"Toy n=16, m={m}, k={k}, t={t}. Both counts agree.")
    print(f"{good} valid subsets out of {comb(16, m)}, {factorial(m) * good} ordered.")
    print(
        "Rejected by independence alone, biclique alone, or both",
        result[True, False],
        result[False, True],
        result[True, True],
    )


if __name__ == "__main__":
    self_test()
