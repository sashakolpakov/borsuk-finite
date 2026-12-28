#!/usr/bin/env python3
"""Verify two smaller finite sections of the E8 pair diameter graph."""

from itertools import combinations, product
from string import ascii_uppercase

from e8_pair import h, overlap, require, roots

# One row for each first root, one column for each second root.
# Both sets are ordered as in e8_pair.roots().
SAME_PLANE = (
    "OAMONMOOOBSQCNENENOONETE",
    "FAAQDDFTQTSQDDQDQDTQDETD",
    "OOROBMOBHBRQBPMNPDFENENN",
    "AAAAAAATQTAAJQAIQDTIDQTI",
    "OAROBAOBBBJSBBARPNBIJBBI",
    "TAROHATTHBNQBQARADTIDQTD",
    "FLSLCLFAFCSQSCESLNFQSECE",
    "MMMDNMFFOBQENCEEENFEFENE",
    "MASGCLOSGCSGCCSSLNOSSBCL",
    "MMMMMMOJOBJGJGEJENOOKBBE",
    "FLBLHLFFFFFFSPRRPDFFFEPE",
    "FASFHLGTQCGGSQGDLDTGDQDD",
    "MMRPBMIBIBJPBPERPPFFFPBF",
    "MAJGJAGJGBJGJBAJAJIIJGJK",
    "HLHHHKFTHHRQDHRDKDTRDQDD",
    "HRBPHRIBIBRCBPRRPPFRRPPR",
    "TATQHATTQQDQDQADAKIIDQDD",
    "TAJPHAITIBJPJQARAKIIIIII",
    "MMSNCLOSCCSGSCEHLKKEKCCK",
    "LLSCHHFSCCSCSCLSCHFRSCPK",
    "ILLLHLFFIIJCSCERPPFFFPPK",
    "MGHNHHGMGMSGJCGHKHMGDGKK",
    "MTENMEDMGMJGJGEJKKIIKKKK",
    "HLHHHHITIHRGHCRKKHIIDCKK",
)


def section(X, axis):
    positions = {0, axis, 4, 4 + axis}
    return [x for x in X if all(i in positions or t == 0 for i, t in enumerate(x))]


def signed_axis(x):
    i, j = [i for i, t in enumerate(x) if t]
    k = i if x[i] == x[j] else j
    return k, x[k]


def check(axis, dimension, degree, count):
    X = roots()
    A, B = section(X, 1), section(X, axis)
    require(len(A) == len(B) == 24, "section size")
    require(
        len(SAME_PLANE) == 24 and all(len(row) == 24 for row in SAME_PLANE),
        "array shape",
    )
    if axis == 1:
        require(
            all(c in ascii_uppercase[:20] for row in SAME_PLANE for c in row), "letters"
        )
        colors = "".join(SAME_PLANE)
    else:
        colors = [(signed_axis(a), next(t for t in b if t)) for a, b in product(A, B)]
    require(len(set(colors)) == count, "number of colors")
    s = [[h(a, c) for c in A] for a in A]
    t = [[h(b, d) for d in B] for b in B]
    n = len(colors)
    deg = [0] * n
    for x, y in combinations(range(n), 2):
        i, j = divmod(x, 24)
        k, l = divmod(y, 24)
        q = overlap(s[i][k], t[j][l])
        require(q >= 1, "unexpected overlap")
        if q == 1:
            deg[x] += 1
            deg[y] += 1
            require(colors[x] != colors[y], "monochromatic diameter pair")
    require(set(deg) == {degree}, "degree")
    print(
        f"Section in dimension {dimension}: {n} points, {sum(deg) // 2:,} edges, {count} colors verified."
    )


if __name__ == "__main__":
    check(2, 30, 106, 16)
    check(1, 22, 220, 20)
