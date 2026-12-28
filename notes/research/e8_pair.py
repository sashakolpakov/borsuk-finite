#!/usr/bin/env python3
"""Exact checks for the finite E8 pair construction. Python standard library only."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path

WITNESS_SIZE = 1338
# A sufficient subset of the witness for the restricted upper bound.
FIXED = {
    1562,
    1600,
    1620,
    1630,
    4442,
    4512,
    4651,
    4792,
    7106,
    7130,
    7138,
    7150,
    7162,
    9340,
    9588,
    10992,
    11186,
    11248,
    12172,
    12184,
    12208,
    12320,
    12376,
    12388,
    14010,
    14042,
    14290,
    15125,
    15190,
    15286,
    15300,
    15464,
    15502,
    29319,
    29383,
    29518,
    31392,
    31718,
    31832,
    32645,
    32670,
    32719,
    32812,
    32866,
    35046,
    35182,
    39859,
    39870,
    39911,
    39931,
    40054,
    42749,
    42918,
    42938,
    43229,
    43438,
    46098,
    47652,
    47748,
}


def require(ok, error):
    if not ok:
        raise ArithmeticError(error)


def roots():
    """Twice each E8 root. Signed pairs first, then the half-integral sector."""
    even = []
    for i, j in combinations(range(8), 2):
        for a, b in product((-2, 2), repeat=2):
            v = [0] * 8
            v[i], v[j] = a, b
            even.append(tuple(v))
    odd = [v for v in product((-1, 1), repeat=8) if sum(v) % 4 == 0]
    return sorted(even) + sorted(odd)


def bar_product(x, y):
    """conj(x) * y in Hamilton's basis."""
    a, b, c, d = x
    s, t, u, v = y
    return (
        a * s + b * t + c * u + d * v,
        a * t - b * s - c * v + d * u,
        a * u + b * v - c * s - d * t,
        a * v - b * u + c * t - d * s,
    )


def h(x, y):
    z = tuple(
        a + b for a, b in zip(bar_product(x[:4], y[:4]), bar_product(x[4:], y[4:]))
    )
    require(all(a % 4 == 0 for a in z), "nonintegral pairing")
    return tuple(a // 4 for a in z)


def norm(x):
    return sum(a * a for a in x)


def overlap(s, t):
    a, b, c, d = s
    u, v, w, z = t
    return (1 + a + u) ** 2 + (b + v) ** 2 + (c + w) ** 2 + (d + z) ** 2


def add_pivot(row, pivots):
    # A lower bound over the rationals via exact elimination over F_101.
    p = 101
    for i in range(len(row)):
        if row[i] % p == 0:
            continue
        if i not in pivots:
            a = pow(row[i], -1, p)
            pivots[i] = [a * x % p for x in row]
            return True
        row = [(x - row[i] * y) % p for x, y in zip(row, pivots[i])]
    return False


def projector(a, b):
    # Upper triangle of 4 xx*, x=(a/2, b/2, 1).
    z = a + b + (2, 0, 0, 0)
    v = [z[i : i + 4] for i in range(0, 20, 4)]
    f = [norm(x) for x in v]
    for x, y in combinations(v, 2):
        rx = (x[0], -x[1], -x[2], -x[3])
        ry = (y[0], -y[1], -y[2], -y[3])
        f.extend(bar_product(rx, ry))
    return f


def rank_witness(X):
    base = {}
    # First find a linearly spanning set of roots augmented by a constant.
    ids = [i for i, x in enumerate(X) if add_pivot([1] + list(x), base)]
    order = ids + [i for i in range(240) if i not in ids]
    pivots = {}
    for i, j in product(order, repeat=2):
        add_pivot(projector(X[i], X[j]), pivots)
        if len(pivots) == 43:
            return
    raise ArithmeticError("rank witness failed")


def check_phase_rows(X, counts):
    # U is the set of Hurwitz units scaled by two.
    units = [p for p in counts if norm(p) == 4]
    allowed = set(X)
    for q in units:
        for x in X:
            a = bar_product((x[0], -x[1], -x[2], -x[3]), q)
            b = bar_product((x[4], -x[5], -x[6], -x[7]), q)
            require(all(t % 2 == 0 for t in a + b), "denominator")
            require(tuple(t // 2 for t in a + b) in allowed, "phase action")
    # Exhaust the small table of possible sums. For each s, count
    # phases g with |1+s*g|² = 1 using q=2g.
    multiplicity = {0: 24, 2: 6, 4: 1}
    for a, b in product(counts, repeat=2):
        s = tuple(x + y for x, y in zip(a, b))
        hits = sum(
            norm(s) + s[0] * q[0] - sum(s[i] * q[i] for i in range(1, 4)) == 0
            for q in units
        )
        require(hits == multiplicity.get(norm(s), 0), "phase counts")


def table(X):
    values = [[h(a, b) for b in X] for a in X]
    counts = Counter(values[0])
    require(all(Counter(row) == counts for row in values), "row profiles")
    require(len(counts) == 49, "pairing count")
    expected = Counter({(0, 24): 1, (2, 8): 24, (4, 1): 24})
    require(Counter((norm(v), f) for v, f in counts.items()) == expected, "D4 types")
    require(all(sum(v) % 2 == 0 for v in counts), "parity")
    check_phase_rows(X, counts)
    freq = Counter()
    lines = Counter()
    for s, t in product(counts, repeat=2):
        weight = counts[s] * counts[t]
        freq[overlap(s, t)] += weight
        lines[norm(tuple(x + y for x, y in zip(s, t)))] += weight
    require(min(freq) == 1 and freq[1] == 8528 and freq[25] == 1, "diameter")
    require(
        lines
        == {
            0: 24 * 89,
            2: 24 * 992,
            4: 24 * 440,
            6: 24 * 704,
            8: 24 * 70,
            10: 24 * 96,
            12: 24 * 8,
            16: 24,
        },
        "projective neighbors",
    )
    print("57,600 distinct points, affine dimension 42, degree 8,528.")
    print("Overlap counts", dict(sorted(freq.items())))
    # Compact lookup for the full graph, with two ordered pairings per test.
    ids = {v: i for i, v in enumerate(counts)}
    codes = [bytes(ids[s] for s in row) for row in values]
    adj = [bytes(overlap(s, t) == 1 for t in counts) for s in counts]
    return codes, adj


def verify_independent(ids, codes, adj):
    require(len(set(ids)) == len(ids), "repeated index")
    require(all(0 <= x < 57600 for x in ids), "invalid index")
    vertices = [divmod(x, 240) for x in ids]
    for k, (i, j) in enumerate(vertices):
        a, b = codes[i], codes[j]
        if any(adj[a[u]][b[v]] for u, v in vertices[:k]):
            raise ArithmeticError(f"diameter edge at position {k}")
    print(
        f"Independent set of {len(ids):,}, all {len(ids) * (len(ids) - 1) // 2:,} pairs checked."
    )


def check_matching(block, extra, codes, adj):
    """Match each vertex outside N[F] but in N(L) to a distinct neighbor in L."""
    options = {}
    for x in extra:
        a, b = divmod(x, 240)
        options[x] = [y for y in block if adj[codes[a][y // 240]][codes[b][y % 240]]]

    owner = {}

    def augment(x, seen):
        for y in options[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in owner or augment(owner[y], seen):
                owner[y] = x
                return True
        return False

    for x in sorted(extra, key=lambda x: len(options[x])):
        require(augment(x, set()), "matching failed")
    require(
        len(owner) == len(extra) and set(owner.values()) == set(extra),
        "matching domain",
    )
    require(
        all(y in block and y in options[x] for y, x in owner.items()), "matching edges"
    )


def export_residual(path, ids, X, codes, adj):
    large = {x for x in ids if norm(h(X[54], X[x % 240])) == 2}
    require(len(large) == 776 and len(FIXED) == 59 and FIXED <= large, "fixed subsets")
    # Collate the forbidden second roots for each possible first pairing.
    # A bit in position j denotes root j. No 57,600 by 57,600 matrix is needed.
    rows = []
    for lookup in adj:
        rows.append(
            [sum(1 << j for j, tag in enumerate(row) if lookup[tag]) for row in codes]
        )

    def neighborhood(centers):
        neighbors = [0] * 240
        for x in centers:
            a, b = divmod(x, 240)
            for i, tag in enumerate(codes[a]):
                neighbors[i] |= rows[tag][b]
        return {
            240 * i + j
            for i in range(240)
            for j in range(240)
            if (neighbors[i] >> j) & 1
        }

    blocked = neighborhood(large)
    extra = blocked - neighborhood(FIXED)
    require(len(blocked) == 55832 and len(extra) == 684, "neighborhood counts")
    check_matching(large - FIXED, extra, codes, adj)
    print("Fixed 59 vertices. Matched all 684 extra vertices to distinct neighbors.")
    residual = sorted(set(range(57600)) - large - blocked)
    require(len(residual) == 992, "residual size")
    require(set(ids) <= set(residual) | large, "residual witness")
    v = [divmod(x, 240) for x in residual]
    edges = [
        (i, j)
        for i, (a, b) in enumerate(v)
        for j in range(i + 1, len(v))
        if adj[codes[a][v[j][0]]][codes[b][v[j][1]]]
    ]
    require(len(edges) == 4470, "residual edges")
    with path.open("x") as out:
        print(len(v), len(edges), len(ids) - len(large) + 1, file=out)
        for i, j in edges:
            print(i, j, file=out)
    print("Residual graph has 992 vertices and 4,470 edges.")


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--residual",
        type=Path,
        help="write the restricted extension problem to a new file",
    )
    args = parser.parse_args()
    X = roots()
    require(len(set(X)) == 240 and all(norm(x) == 8 for x in X), "roots")
    rank_witness(X)
    codes, adj = table(X)
    data = Path(__file__).with_name("e8_independent.txt")
    ids = list(map(int, data.read_text().split()))
    require(len(ids) == WITNESS_SIZE, "witness length")
    verify_independent(ids, codes, adj)
    if args.residual is not None:
        export_residual(args.residual, ids, X, codes, adj)


if __name__ == "__main__":
    verify()
