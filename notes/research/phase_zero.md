# Colorings from short vanishing sums

Consider the [seven-phase family](phase_orders.md). For this note
edges mean **orthogonality**. Whenever an orthogonal pair exists,
these are exactly the diameter edges. We prove the following bounds,
valid also for any subset with these edges.

| Order $N$ | Colors |
|---|---:|
| $6\nmid N$ and $10\nmid N$ | 7 |
| $6\nmid N$ | 37 |
| $N\equiv2\bmod4$, $5\nmid N$, $7\nmid N$ | 32 |
| $3\mid N$, $9\nmid N$, $5\nmid N$, $7\nmid N$ | 27 |
| $5\mid N$, $25\nmid N$, $6\nmid N$, $7\nmid N$ | 25 |

The 37-color proof works on arbitrary complex phases provided that each
orthogonality relation has one of the two stated decompositions below.

## What raising the conductor changes

We use a short version of the vanishing-sums argument. Separate any
zero sum of roots of unity into minimal nonempty vanishing subsums.
Divide the terms of one minimal subsum of length $s$ by its first
term and let $m$ be the least common multiple of the resulting orders.
Then $m$ is squarefree and has no prime factor greater than $s$.

Indeed if $p^2\mid m$, then the extension from the $(m/p)$-th to
the $m$-th cyclotomic field has degree $p$ by the cyclotomic degree
formula. Group terms by the exponent of $\zeta_m$ modulo $p$.
Independence of $1,\zeta_m,\ldots,\zeta_m^{p-1}$ over the smaller field
forces all groups to sum separately to zero. Minimality leaves only
the group containing 1, contradicting the definition of $m$. If $p$
divides $m$ exactly once, write each term as
$\zeta_p^j\eta$ with $\eta\in\mu_{m/p}$, the group of $(m/p)$-th roots.
The degree is now $p-1$ and the only relation on the $p$ powers over
the smaller field is a multiple of $1+\cdots+\zeta_p^{p-1}=0$.
Thus the sums of the $\eta$ in each of the $p$ groups coincide.
They cannot all vanish by the same minimality argument. In particular
$p\le s$.

Two immediate consequences apply to the whole tower.

* For an orthogonality test between two rows, group their seven
  coordinate ratios by coset of $\mu_{\gcd(N,210)}$ in $\mu_N$.
  The test succeeds precisely when the sum in **each** coset vanishes.
  Each minimal subsum lies in one coset by the preceding argument.
* Write $N=AB$ where all prime factors of $A$ are at most seven and
  all prime factors of $B$ are larger. The decomposition
  $\mu_N=\mu_A\times\mu_B$ gives a coordinatewise projection to
  $\mu_A$ well defined modulo simultaneous rotation. It preserves
  orthogonality since the $\mu_B$ component is constant in each
  minimal subsum and factors out. The inclusion in the other direction
  also preserves edges. Hence both full orthogonality graphs have
  **the same chromatic number**. This argument retains the entire
  prime powers in $A$. Deleting higher digits of a small prime by
  rounding need not respect the cosets of the coordinate ratios.

## The short list of relations used here

If $6\nmid N$, any vanishing sum of seven $N$-th roots consists of
either a rotated regular heptagon, or a rotated regular pentagon and
an opposite pair. The two rotations in the second description can
be independent.

To prove this, take the largest prime $p$ of a minimal subsum as
above. If $p=7$ each group is a singleton, yielding the heptagon.
If $p=5$ there is a singleton group. After rotation the common sum
is 1, and the remaining factors are in $\mu_2$ or in $\mu_3$, since
$6\nmid N$. In $\mu_2$ any extra terms would contain a cancelling
pair. In $\mu_3$ the three counts summing as roots to 1 are
$(j+1,j,j)$ for an integer $j\ge0$, so any extra terms contain a
vanishing triple. Minimality gives only a pentagon. The cases $p=2,3$
give opposite pairs and equilateral triples directly. The only
possible partitions of seven without both two and three available
are $7$ and $5+2$.

For $5\nmid N$ and $7\nmid N$ the same argument allows only $3+2+2$.
Indeed for $p=3$ the remaining factors can be signs, but within a
group there cannot be opposite signs. The three groups then have the
same sign and size. A size above one would already contain a vanishing
triple. For $N\equiv2\bmod4$, exponents on the triple have the same
parity and each opposite pair has one of each parity. No six entries
of a contact difference can agree in parity. Coloring by the parities
of $a_2-a_1,\ldots,a_6-a_1$ uses 32 colors.

There are two more simple colorings by disjoint pairs.

* For the fourth row of the table, a $3+2+2$ difference has odd
  multiplicity in **each** residue modulo three. The triangle gives
  every residue once since $N/3$ is a unit modulo three. Each opposite
  pair then contributes twice to one residue. Color by
  $(a_2-a_1,a_4-a_3,a_6-a_5)\bmod3$. Equal colors would leave just
  one odd multiplicity, because the first six entries form three
  equal-residue pairs.
* In the last row only $5+2$ can occur. The pentagon gives all five
  residues modulo five once, and the pair contributes twice to one
  residue. Thus no two disjoint pairs can both be equal-residue pairs.
  Use $(a_2-a_1,a_4-a_3)\bmod5$.

## A torus partition with 37 colors

Write phases as numbers in $\mathbb R/\mathbb Z$, in turns. For each
row use just its first three entries and subtract the first from the
other two to obtain $x,y$. For a heptagon the difference in $x$
across an edge is a nonzero multiple of $1/7$. Thus coloring $x$ by
seven equal half-open intervals already handles the first row of the
table.

To handle both the heptagon and $5+2$, it suffices to have, for two
points of a single color, lifts of their coordinate differences $u,v$
such that
$$
            |u|,\ |v|,\ |u-v| < 1/5 .
$$
For $5+2$, two of the first three ratios belong to the same polygon,
so have circular distance at least $1/5$. For a heptagon, some two
of the three vertices have distance at least $2/7$. Either case is
impossible.

Scale both coordinates by 37, so the period lattice is $37\mathbb Z^2$.
Use the 37 centers given modulo periods by the lattice generated by
$$
            A=(7,3),\qquad B=(4,7).
$$
Its determinant is 37 and it contains the period lattice by the
adjugate identity. Use the norm
$\|(x,y)\|=\max(|x|,|y|,|x-y|)$. Every point of the plane is within
distance $11/3$ of some lattice point.

Indeed the two triangles of the fundamental parallelogram are
interchanged by $P\mapsto A+B-P$, so consider the triangle with
vertices $0,A,B$. Here $0\le x,y\le7$ and $-3\le x-y\le4$.
If $\max(x,y)\le11/3$, use the origin. When the maximum exceeds $11/3$ there are two cases.

* If $x-y\ge1/3$, then $x>11/3$, $0\le y\le20/3$ and
  $1/3\le x-y\le4$. These give $\|(x,y)-A\|\le11/3$.
* If $x-y<1/3$, then $y>10/3$, $x>1/3$ and $-3\le x-y<1/3$.
  These give $\|(x,y)-B\|\le11/3$.

Choose the first covering center in any fixed ordering modulo periods.
For two points of one color, adjust lifts to use the same center.
Their difference has norm at most $22/3$ at the scaled size.
Dividing by 37 gives $22/111<1/5$, as required.
