"""Exact small-height checks for the point counts in bicliques44.tex.

Run with Python 3.10+ and no external packages. The default checks use
two different recursions for K(10,10) at B^2=2 and direct enumeration for
smaller examples, including K(2,2) at B=2.

count(n, norm2, a, b) returns {(left rank, right rank): labeled count}.
Here n is the vector dimension, norm2 is the *squared* cutoff, and each
side is an ordered list of distinct primitive lines. All cross inner
products vanish. There is no condition on inner products within one side.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, isqrt, perm


def check(ok):
    if not ok:
        raise ArithmeticError("biclique check failed")


@cache
def ball(n, norm2):
    """One representative of each primitive line, first nonzero positive."""

    def extend(row, budget, content):
        if len(row) == n:
            if content == 1:
                yield row
            return
        h = isqrt(budget)
        for x in range(-h if content else 0, h + 1):
            yield from extend(row + (x,), budget - x * x, gcd(content, x))

    return tuple(extend((), norm2, 0))


# First count at B^2=2. Track the common nullspace of an ordered list.
# Its coordinates are zero or equal up to signs within disjoint blocks.
# Signed permutations preserve the ball, so positive blocks of sorted
# sizes suffice. A new equation has at most two nonzero coefficients.


@cache
def transitions(n, blocks):
    steps = Counter()
    for row in ball(n, 2):
        pos = 0
        touched = []
        for j, size in enumerate(blocks):
            if sum(row[pos : pos + size]):
                touched.append(j)
            pos += size
        check(len(touched) <= 2)
        new = list(blocks)
        if len(touched) == 1:
            new.pop(touched[0])  # The coefficient can be 1, -1, 2 or -2.
        elif len(touched) == 2:
            i, j = touched
            new[i] += new.pop(j)
        steps[tuple(sorted(new))] += 1
    return tuple(steps.items())


@cache
def nullspaces(n, length):
    """Counts of ordered lists in the n^2-point ball, by nullspace type."""
    if length == 0:
        return (((1,) * n, 1),)
    if length > n * n:
        return ()
    result = Counter()
    for old, ways in nullspaces(n, length - 1):
        for new, multiplicity in transitions(n, old):
            # Every previously chosen line vanishes on the nullspace.
            if old == new:
                multiplicity -= length - 1
            check(multiplicity >= 0)
            if multiplicity:
                result[new] += ways * multiplicity
    check(sum(result.values()) == perm(n * n, length))
    return tuple(result.items())


def by_nullspace(n, a, b):
    ranks = Counter()
    for blocks, left in nullspaces(n, a):
        # The right ball consists of the f^2 lines on singleton blocks
        # and one independent line on each double block. No vector using
        # a larger block has norm square <= 2.
        f, e = blocks.count(1), blocks.count(2)
        for j in range(min(e, b) + 1):
            factor = left * comb(e, j) * perm(b, j)
            for tail, ways in nullspaces(f, b - j):
                ranks[n - len(blocks), j + f - len(tail)] += factor * ways
    return dict(ranks)


# Second count, using only scalar binomial recursions. A line is a marked
# vertex (axis) or a signed edge (two choices) on the coordinate set.
# First count connected configurations by removing the component of the
# least vertex. An ordinary simple graph has no marks and one edge type.


@cache
def connected(n, m, simple):
    def all_sets(k, size):
        return comb(comb(k, 2) if simple else k * k, size)

    return all_sets(n, m) - sum(
        comb(n - 1, k - 1) * connected(k, j, simple) * all_sets(n - k, m - j)
        for k in range(1, n)
        for j in range(m + 1)
    )


@cache
def full_support(n, m):
    """Unordered m-subsets using all n coordinates, distributed by rank."""
    if n == 0:
        return ((0, 1),) if m == 0 else ()
    if m > n * n or 2 * m < n:
        return ()
    ranks = Counter()
    for k in range(1, n + 1):
        for j in range(1, min(m, k * k) + 1):
            # A connected component has rank k-1 iff its equations admit
            # a nonzero vector. Then it has no mark or double edge, and
            # the edge choices come from vertex signs modulo global sign.
            low = 2 ** (k - 1) * connected(k, j, True)
            high = connected(k, j, False) - low
            check(low >= 0 and high >= 0)
            for r, ways in full_support(n - k, m - j):
                scale = comb(n - 1, k - 1) * ways
                if low:
                    ranks[r + k - 1] += scale * low
                if high:
                    ranks[r + k] += scale * high
    # Inclusion-exclusion gives a separate check on the total.
    check(
        sum(ranks.values())
        == sum((-1) ** (n - i) * comb(n, i) * comb(i * i, m) for i in range(n + 1))
    )
    return tuple(ranks.items())


def by_support(n, a, b):
    """Count both sides together by the intersection of their supports."""
    # A shared coordinate forces a common pair of coordinates with
    # opposite edge choices. No other edge or axis can use that pair.
    # For k disjoint pairs the 2^k sign choices cancel the 2^k divisor
    # for unordered endpoints. The other supports i,j must be disjoint.
    ranks = Counter()
    for k in range(min(a, b, n // 2) + 1):
        free = n - 2 * k
        scale = perm(n, 2 * k) // factorial(k) * factorial(a) * factorial(b)
        for i in range(free + 1):
            for j in range(free - i + 1):
                factor = scale * comb(free, i) * comb(free - i, j)
                for r, left in full_support(i, a - k):
                    for s, right in full_support(j, b - k):
                        ranks[k + r, k + s] += factor * left * right
    return dict(ranks)


# At B^2 <= 4 every primitive vector has entries in {0,+1,-1}.
# For K(1,b) and K(2,b), b <= 2, count common neighbors by a small
# generating function. Ordered distinct lists of length <=2 have full rank.


@cache
def common(n, h, p, q, same, opposite):
    """Number of lines perpendicular to one or two given lines.

    Their support sizes are p,q and the common coordinates are split
    by equal/opposite signs. A zero q omits the second constraint.
    """
    i = same + opposite
    columns = (
        [(1, 1)] * same
        + [(1, -1)] * opposite
        + [(1, 0)] * (p - i)
        + [(0, 1)] * (q - i)
        + [(0, 0)] * (n - p - q + i)
    )
    poly = Counter({(0, 0, 0): 1})
    for x, y in columns:
        nxt = poly.copy()
        for (w, u, v), mult in poly.items():
            if w < h:
                for sign in (-1, 1):
                    nxt[w + 1, u + sign * x, v + sign * y] += mult
        poly = nxt
    total = sum(poly[w, 0, 0] for w in range(1, h + 1))
    check(total % 2 == 0)
    return total // 2


def neighbor_histogram(n, h, a):
    """Distribution of common-neighbor counts for ordered a-tuples."""
    check(a in (1, 2) and 1 <= h <= 4)
    out = Counter()
    for p in range(1, min(n, h) + 1):
        first = comb(n, p) * 2 ** (p - 1)
        if a == 1:
            out[common(n, h, p, 0, 0, 0)] += first
            continue
        for q in range(1, min(n, h) + 1):
            for i in range(max(0, p + q - n), min(p, q) + 1):
                for same in range(i + 1):
                    if i == p == q and same in (0, i):
                        continue  # Two signs of the same projective line.
                    k = common(n, h, p, q, same, i - same)
                    out[k] += (
                        first
                        * comb(p, i)
                        * comb(i, same)
                        * comb(n - p, q - i)
                        * 2 ** (q - i)
                    )
    if a == 2:
        # The second vector was counted with both signs.
        check(all(x % 2 == 0 for x in out.values()))
        out = Counter({k: v // 2 for k, v in out.items()})
    return out


def count(n, norm2, a, b):
    """Labeled counts by rank. All side sizes for norm2 <= 2.
    For norm2 in {3,4} both sizes must be at most two.
    """
    if not all(type(x) is int and x > 0 for x in (n, norm2, a, b)):
        raise ValueError("positive integer parameters required")
    if norm2 == 1:
        total = perm(n, a + b)
    elif norm2 == 2:
        return by_nullspace(n, a, b)
    elif norm2 <= 4 and max(a, b) <= 2:
        total = sum(v * perm(k, b) for k, v in neighbor_histogram(n, norm2, a).items())
    else:
        raise ValueError("unsupported height or side size")
    return {(a, b): total} if total else {}


# Direct graph checks, independent of the two decompositions.


@cache
def graph(n, h):
    rows = ball(n, h)
    adj = [0] * len(rows)
    for i, x in enumerate(rows):
        for j in range(i):
            if sum(r * s for r, s in zip(x, rows[j])) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return tuple(adj)


def rank(rows):
    basis = []
    for row in rows:
        for pos, pivot in basis:
            if row[pos]:
                row = tuple(pivot[pos] * a - row[pos] * b for a, b in zip(row, pivot))
        if any(row):
            basis.append((next(i for i, x in enumerate(row) if x), row))
    return len(basis)


def bits(v):
    while v:
        bit = v & -v
        yield bit.bit_length() - 1
        v ^= bit


def naive(n, h, a, b):
    """Enumerate unordered left sets and their common-neighbor subsets."""
    rows, adj = ball(n, h), graph(n, h)
    ranks = Counter()
    for left in combinations(range(len(rows)), a):
        available = (1 << len(rows)) - 1
        for i in left:
            available &= adj[i]
        k = available.bit_count()
        if k < b:
            continue
        r = a if a < 3 else rank(rows[i] for i in left)
        if b <= 2:
            ranks[r, b] += comb(k, b)
        else:
            for right in combinations(bits(available), b):
                ranks[r, rank(rows[i] for i in right)] += 1
    return {k: v * factorial(a) * factorial(b) for k, v in ranks.items()}


def verify():
    for n in range(2, 7):
        for a, b in ((1, 1), (1, 2), (2, 2), (2, 3), (3, 2)):
            check(naive(n, 2, a, b) == count(n, 2, a, b))
    for n in (4, 5):
        check(naive(n, 2, 3, 3) == count(n, 2, 3, 3))

    n = 9
    for h in range(1, 5):
        adj = graph(n, h)
        order = len(adj)
        check(order == sum(comb(n, k) * 2 ** (k - 1) for k in range(1, h + 1)))
        one = Counter(v.bit_count() for v in adj)
        two = Counter(
            (adj[i] & adj[j]).bit_count() for i, j in combinations(range(order), 2)
        )
        check(one == neighbor_histogram(n, h, 1))
        check(two + two == neighbor_histogram(n, h, 2))
        check(sum(one.values()) == order and sum(two.values()) == comb(order, 2))
        check(
            naive(n, h, 1, 2)
            == count(n, h, 1, 2)
            == {(r, s): v for (s, r), v in count(n, h, 2, 1).items()}
        )
        c22 = count(n, h, 2, 2).get((2, 2), 0)
        check(c22 == sum(2 * perm(k, 2) * v for k, v in two.items()))
        check(c22 == (3024, 7021728, 846633312, 37621975104)[h - 1])
        print(f"B^2={h}  vertices={order}  labeled K(2,2)={c22}")

    for a in range(1, 11):
        for b in range(1, 11):
            result = count(n, 2, a, b)
            check(result == by_support(n, a, b))
            check(result == {(s, r): v for (r, s), v in count(n, 2, b, a).items()})
            for (r, s), v in result.items():
                check(1 <= r <= a and 1 <= s <= b and r + s <= n)
                check(v > 0 and v % (factorial(a) * factorial(b)) == 0)
    check(count(n, 1, 10, 10) == {})
    ranks = count(n, 2, 10, 10)
    check(
        ranks
        == {
            (4, 4): 532960594905303613440000,
            (4, 5): 42899285474626842132480000,
            (5, 4): 42899285474626842132480000,
        }
    )
    total = sum(ranks.values())

    # Hand count ignoring ranks, one side distinguished, both unordered.
    # With k shared pairs, each remaining side needs i^2 >= 10-k lines
    # on i coordinates. For k>=2 this is impossible since 2k+i+j<=9.
    # For k=0 choose supports (4,4) or (4,5) up to exchange. For k=1
    # the possible remaining supports are (3,3) or (3,4). Subtract
    # subsets of a larger ball omitting a coordinate, which cannot omit two.
    no_shared = (
        comb(9, 4)
        * comb(16, 10)
        * (5 * comb(16, 10) + 2 * (comb(25, 10) - 5 * comb(16, 10)))
    )
    one_shared = 2 * comb(9, 2) * comb(7, 3) * (4 + 2 * (comb(16, 9) - 4))
    check(total == (no_shared + one_shared) * factorial(10) ** 2)
    check(total == 3278033473680 * 2 * factorial(10) ** 2)
    print("B^2=2  labeled K(10,10) by (left rank, right rank)")
    for key, v in sorted(ranks.items()):
        print(f"  {key}  {v}")
    print(f"labeled={total}  unlabeled={total // (2 * factorial(10) ** 2)}")
    print("All exact checks passed.")


if __name__ == "__main__":
    verify()
