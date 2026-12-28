#!/usr/bin/env python3
"""Finite Borsuk search in products of residue rings.
Every reported cover is checked against the full set of diameter differences.
"""

import math
import random
from collections import Counter
from functools import lru_cache
from itertools import product

import numpy as np


class Group:
    def __init__(self, orders):
        self.orders = orders
        self.n = math.prod(orders)
        self.x = np.array(list(product(*(range(m) for m in orders))), dtype=np.int32)
        self.index = np.array(
            [math.prod(orders[i + 1 :]) for i in range(len(orders))], dtype=np.int32
        )
        if self.n > 1024 or math.lcm(*orders) > 60:
            raise ValueError("outside the small-integer search range")
        self.columns = {}
        self.frequencies = {}
        seen = set()
        # Sum the complex characters of a full Galois orbit into a real column.
        for h in self.x[1:]:
            n = math.lcm(*(m // math.gcd(int(b), m) for b, m in zip(h, orders)))
            if tuple(h) in seen:
                continue
            units = [k for k in range(n) if math.gcd(k, n) == 1]
            orbit = [tuple(h * k % orders) for k in units]
            seen.update(orbit)
            d = len(units)
            # Use a sum over divisors computed without floating point.
            r = self.ramanujan(n)
            z = self.x @ (h * n // orders) % n
            self.columns.setdefault(d, []).append(r[z])
            self.frequencies.setdefault(d, []).append(tuple(int(t) for t in h))
        if (
            len(seen) != self.n - 1
            or sum(k * len(a) for k, a in self.columns.items()) != self.n - 1
        ):
            raise ArithmeticError("Galois orbit partition")
        self.basis = [
            (n, j) for n in sorted(self.columns) for j in range(len(self.columns[n]))
        ]
        self.table = np.array([self.columns[n][j] for n, j in self.basis])
        self.cost = [n for n, _ in self.basis]

    @staticmethod
    @lru_cache(None)
    def ramanujan(n):
        return np.array(
            [
                sum(
                    Group.mobius(k) * (n // k)
                    for k in range(1, n + 1)
                    if n % k == 0 and j % (n // k) == 0
                )
                for j in range(n)
            ],
            dtype=np.int32,
        )

    @staticmethod
    def mobius(n):
        k = 2
        sign = 1
        while k * k <= n:
            if n % k == 0:
                n //= k
                if n % k == 0:
                    return 0
                sign *= -1
            k += 1
        return sign if n == 1 else -sign

    def pick(self, d, rng):
        # Try to reach d, skipping attempts that reach a dead end.
        pool = {k: list(range(len(a))) for k, a in self.columns.items()}
        start = {}
        h = 0
        for k in sorted(pool):
            start[k] = h
            h += len(pool[k])
        result = []
        while d:
            options = [
                k
                for k in pool
                if pool[k]
                and k <= d
                and (k == d or (d - k) % 2 == 0 or (len(pool.get(1, [])) > (k == 1)))
            ]
            if not options:
                return None
            k = rng.choice(options)
            a = pool[k]
            i = rng.randrange(len(a))
            result.append(start[k] + a[i])
            a[i] = a[-1]
            a.pop()
            d -= k
        return result

    def close(self, support, rng):
        # With positive integer weights, tilt individual columns to create
        # additional contacts. Retain the most contacts and then the smallest
        # multiplicity of a point.
        M = self.table[support]
        weights = np.ones(len(M), dtype=np.int64)
        y = weights @ M

        def quality(z):
            return np.count_nonzero(z == z.min()), -np.count_nonzero(z == z[0])

        scores = quality(y)
        best = scores, y, weights
        for _ in range(3):
            ids = list(range(len(M)))
            rng.shuffle(ids)
            improved = False
            for a in ids[:10]:
                # Slope M_a. Compute every single-coordinate breakpoint
                # on the lower envelope using only integer arithmetic.
                ma = M[a]
                u = np.unique(ma)
                minima = [int(y[ma == v].min()) for v in u]
                for j, b in enumerate(u):
                    for k, c in enumerate(u[:j]):
                        p, q = minima[k] - minima[j], int(b - c)
                        if p == 0 or p <= -weights[a] * q:
                            continue
                        z = q * y + p * ma.astype(np.int64)
                        hit = quality(z)
                        if hit > best[0]:
                            w = q * weights
                            w[a] += p
                            best = hit, z, w
                            improved = True
            if not improved:
                break
            _, y, weights = best
        return y, weights

    def color(self, y, target):
        edges = np.flatnonzero(y == y.min())
        if y.min() >= y[0]:
            raise ArithmeticError("collapsed point set")
        if len(edges) < target:
            return len(edges) + 1, "degree"
        vert = self.x
        col = np.zeros(self.n, dtype=np.int32)
        # First-fit by whole independent sets, marking neighbors in batches.
        for color in range(1, target + 1):
            available = col == 0
            while available.any():
                i = available.argmax()
                col[i] = color
                available[i] = False
                T = ((vert[i] + vert[edges]) % self.orders) @ self.index
                available[T] = False
            if col.min() > 0:
                for j in edges:
                    J = ((vert + vert[j]) % self.orders) @ self.index
                    if np.any(col[J] == col):
                        raise ArithmeticError("edge in a color")
                return color, "explicit"
        for k in sorted(self.frequencies):
            for h in self.frequencies[k]:
                n = math.lcm(
                    *(m // math.gcd(int(t), m) for t, m in zip(h, self.orders))
                )
                if n <= target:
                    a = np.asarray(h, dtype=np.int32) * n // self.orders
                    if np.all((self.x[edges] @ a) % n != 0):
                        return n, "character"
        return None, "unknown"


def run(groups, repeat=8):
    rng = random.Random(302643)
    summary = Counter()
    rank = Counter()
    for orders in groups:
        g = Group(orders)
        results = []
        for d in range(4, 44):
            for _ in range(repeat):
                s = g.pick(d, rng)
                if not s:
                    continue
                y, w = g.close(s, rng)
                if y[0] != sum(g.cost[j] * int(z) for j, z in zip(s, w)):
                    raise ArithmeticError("diagonal")
                k, t = g.color(y, d + 1)
                u = g.n // np.count_nonzero(y == y[0])
                z = int(np.count_nonzero(y == y.min()) * u // g.n)
                results.append((d, k, t, u, z))
                summary[t] += 1
                rank[d] += 1
                if k is None:
                    print("OPEN", orders, d, u, z, s, w.tolist(), flush=True)
        print(
            orders,
            len(results),
            "trials,",
            len({r[0] for r in results}),
            "ranks,",
            dict(Counter(r[2] for r in results)),
            flush=True,
        )
    print("By dimension", dict(sorted(rank.items())))
    print(sum(rank.values()), "trials.", dict(summary))
    if min(rank.values()) <= 0 or set(rank) != set(range(4, 44)) or summary["unknown"]:
        raise ArithmeticError("Unresolved cases")


if __name__ == "__main__":
    run(
        [
            (4, 4, 4, 2, 2),
            (6, 6, 6),
            (12, 6, 2),
            (10, 10, 2),
            (8, 8, 4),
            (2,) * 8,
            (3, 3, 3, 3, 3, 2),
            (12, 12, 2),
            (30, 6, 2),
            (4, 4, 4, 4, 2),
            (8, 4, 4, 4),
            (5, 5, 5, 2, 2),
            (7, 7, 2, 2),
            (24, 4, 2),
            (16, 8, 4),
            (20, 10, 2),
            (6, 6, 6, 2),
            (8, 8, 8, 2),
            (2,) * 10,
            (4, 4, 4, 4, 4),
            (9, 9, 6),
            (15, 15, 2),
        ]
    )
