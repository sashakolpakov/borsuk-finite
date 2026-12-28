# Finite search over products of cyclic groups

The [script](finite_scan.py) tested 6,636 choices of frequencies
and positive weights across 22 finite groups, with trials at every
affine dimension from 4 through 43. This includes 168 trials at
dimension 30. All trials admitted a partition into at most $d+1$
parts. These are sampled constructions. Counts include repeated
or isometric examples. The search does not exhaust any dimension.

## The real coordinates

Let $G=\prod_i\mathbb Z/m_i$. The character indexed by $h\in G$ is
$\chi_h(x)=\exp(2\pi i\sum h_i x_i/m_i)$. For a nonzero index of
order $s$ take all $\chi_{uh}$ with $u$ a unit modulo $s$.
A conjugate pair contributes two real coordinates, the cosine and
sine of the phase scaled by $\sqrt{2w}$ for the chosen weight $w>0$.
An order-two character contributes one real coordinate scaled by
$\sqrt w$. Select disjoint such orbits and concatenate the coordinates.

For each orbit this sums all primitive conjugates, as in the trace
from $\mathbb Q(\zeta_s)$ to $\mathbb Q$. Orthogonality of the
characters on $G$ gives affine dimension exactly
$d=\sum_{\rm orbits}\varphi(s)$, even if the map identifies some
elements of the group. Indeed all coordinates have mean zero, and
the indicated cosine and sine pairs constitute independent real
columns.

For a difference $x$ let $j=\sum_i (sh_i/m_i)x_i\bmod s$. The
contribution to the Gram kernel $K(x)$ is $w c_s(j)$, where
$$
 c_s(j)=\sum_{\gcd(u,s)=1}\exp(2\pi i uj/s)
       =\sum_{k\mid s,\ (s/k)\mid j}\mu(k)s/k .
$$
Insert $\mathbf 1_{\gcd(u,s)=1}=\sum_{k\mid\gcd(u,s)}\mu(k)$
and sum the geometric series. This gives an integer formula for
the entire Gram kernel. Squared distances are $2(K(0)-K(x))$.

## Dimensions one to three

There is a short direct check for **all** full finite abelian
character orbits of dimension $d\le3$, even if a conjugate pair
has no other Galois conjugates in the support. In these dimensions
the coordinates are either entirely signs or include exactly one
circle and at most one sign.

* With one or two distinct nonconstant signs the image is the
  full sign cube, so only antipodal pairs attain the diameter.
  With three signs either the image is the full cube again or it
  has at most four vertices. In the latter case give each point
  its own color.
* A circle alone gives a regular polygon. From any vertex at most
  two other vertices are farthest, so three colors suffice.
* A circle of order $m$ and one sign have image a subgroup of
  $(\mathbb Z/m)\times\{\pm1\}$ projecting onto both factors.
  If both signs occur at one phase, translation gives the full
  product. Every diameter pair then differs in sign. Otherwise
  the sign is a homomorphism on the phases and must be $(-1)^j$
  on phase $j$, with $m$ even. Among even differences only those
  nearest $m/2$ can maximize distance. The same holds separately
  among odd differences, since the sign contribution is constant
  within each parity. One parity has the unique difference $m/2$
  and the other has at most two closest differences. Thus degree
  is at most three, and four colors suffice.

These cases use no random trials and are excluded from the counts.

## Which configurations were checked?

The group list, seed 302643 and trial counts are in the script. For
each target dimension, sample orbits without replacement using their
dimension costs. Skip choices for which this sampling rule cannot
fill the last few dimensions. Start with unit weights and vary one
weight at a time. Each trial retains the weight vector after at most
three rounds of improvements.

When one weight changes by $t$, each entry is an affine function of
$t$ with integer slope $c_s(j)$. For each slope only the least
intercept is needed to find the minimum. The code tests intersections
of pairs of the remaining lines at which the weight stays positive.
It prefers larger numbers of minimizing group differences and breaks
ties in favor of more distinct points. Only the final configuration
in each trial is counted. The procedure tests at most ten selected
coordinates per round.

At a rational displacement $p/q$ the program multiplies all weights
by $q$ and adds $p$ to the varying weight, leaving the distance
comparisons exact. For the listed groups all orders are at most 60.
Before an update let $D=K(0)$, initially at most 43. All kernel values
have magnitude at most $D$. Thus $q\le120$, $|p|\le2D$ and the new
diagonal is at most $240D$. There are at most three updates, so
signed 64-bit arithmetic suffices. Character indices and the group
tables also fit in the indicated smaller integer types.

## Coloring the actual diameter graph

Take **all** differences at the minimum of $K$. The code found the
following certificates in the recorded run.

| Check | Trials |
|---|---:|
| At most $d$ minimizing differences, so greedy coloring needs at most $d+1$ colors | 4,695 |
| Explicit first-fit partition, checked against every diameter difference | 1,932 |
| Character of order at most $d+1$ nontrivial on every diameter difference | 9 |

A character in the last row is itself a proper coloring. When group
elements have identical images, choose one representative of each
image and use its color. The recorded run used Python 3.14 and NumPy
2.4.4. From the repository root run

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B notes/research/finite_scan.py
~~~
