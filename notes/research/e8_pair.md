# A finite diameter graph on 57,600 points in dimension 42

**Open target.** Does this graph require at least 44 colors?
If so, it is a counterexample to finite Borsuk in dimension 42.
A sufficient condition is $\alpha\le1339$, where $\alpha$ is the
largest size of an independent set. Indeed $43\cdot1339=57577<57600$.

**Verified so far.** The [witness](e8_independent.txt) proves
$\alpha\ge1338$. A separate exhaustive calculation proves that the
largest independent set containing **59 specified vertices** has size
exactly 1338. The unrestricted upper bound is unknown. These
calculations do not certify a new dimension of failure.

## Construction

Take the following 240 vectors $X\subset\mathbb R^8$ of squared norm 2.

* For each pair of positions, put independent signs $\pm1$ there
  and zero elsewhere, giving 112 vectors.
* Use all 128 vectors with entries $\pm1/2$ and an even number of
  negative signs.

Regard the two consecutive blocks of four coordinates as quaternions
in the basis $1,i,j,k$. For each $a,b\in X$ take the column
$x=(a,b,1)\in\mathbb H^5$ and the projector $P_x=xx^*/5$.
All $240^2$ projectors are distinct since the last column recovers
$x$. We use the real Frobenius inner product. With
$h(a,c)=\bar a_1c_1+\bar a_2c_2$,
$$
 \|P_x-P_y\|_F^2=2-\frac2{25}|1+h(a,c)+h(b,d)|^2,\qquad y=(c,d,1).
$$
Indeed the real part of the trace is cyclic, so the inner product
of the two unit projectors is $|x^*y|^2/25$.

The real space of quaternionic Hermitian matrices of order five
has dimension $5+4\binom52=45$. Here the first two diagonal entries
sum to $2/5$, the next two sum to $2/5$, and the last is $1/5$.
The three independent constraints leave dimension 42. The
[checker](e8_pair.py) finds 43 linearly independent rows of
coordinates for $20P_x$ modulo 101. A nonzero minor modulo 101 is
nonzero over the reals. Since the last diagonal entry is constant
and nonzero, the affine dimension is exactly 42.

## The diameter occurs at a positive overlap

For every fixed $a$, the multiset of $h(a,c)$ for $c\in X$ has this
simple description. Each quaternion is identified with four real entries.

| Value | Number of different values | Multiplicity of each |
|---|---:|---:|
| Zero | 1 | 24 |
| Two nonzero entries, each $\pm1$ | 24 | 8 |
| One entry equal to $\pm2$, or four entries equal to $\pm1$ | 24 | 1 |

The checker verifies this table on all 240 rows. Every entry of the
pairing is integral, and the sum of its four coordinates is even.
Thus $1+h(a,c)+h(b,d)$ has odd coordinate sum and squared norm at least
one. Equality occurs, for instance when $h(a,c)=h(b,d)=0$.
Consequently the diameter is $\sqrt{48}/5$. Two vertices are adjacent
precisely when $h(a,c)+h(b,d)$ belongs to
$$
      \{0,-2,-1\pm i,-1\pm j,-1\pm k\}.
$$
This is why counting only orthogonal pairs would lose the whole graph.
The squared absolute inner product of the normalized columns at
the diameter is $1/25$.

Each row of the graph can be counted by examining only $49^2$ pairs
of values with the indicated multiplicities. This yields degree
8,528 and 245,606,400 undirected edges. The full adjacency matrix
need never be stored.

## Grouping into sets of 24

Let $U$ consist of the eight signed quaternionic basis elements and the
sixteen quaternions $(\pm1\pm i\pm j\pm k)/2$. These are the Hurwitz
units. Each sends $X$ to itself by right multiplication, checked
directly in the program. The simultaneous action
$(a,b)\mapsto(ag,bg)$ is free, so it gives 2,400 groups of size 24.
Only the first four quaternionic coordinates are rotated. The
last coordinate 1 stays fixed.

Put $s=h(a,c)+h(b,d)$. For the second vertex with representative
$(cg,dg)$ the edge test becomes $|1+sg|^2=1$. Equivalently
$2\operatorname{Re}(sg)=-|s|^2$. In particular only $|s|^2\le4$
can give edges. The table gives the number of groups of each type
relative to any vertex, and the number of neighbors in each such group.

| $\lvert s\rvert^2$ | Groups | Neighbors per group |
|---:|---:|---:|
| 0 | 89 | 24 |
| 2 | 992 | 6 |
| 4 | 440 | 1 |
| 6 | 704 | 0 |
| 8 | 70 | 0 |
| 10 | 96 | 0 |
| 12 | 8 | 0 |
| 16 | 1 | 0 |

The group counts follow by convolving the pairing table and dividing
by 24, since right multiplication preserves $|s|$. For $|s|^2=2$
one finds two signed basis elements and four half-sign units satisfying
the equation. For $|s|^2=4$ the unique solution is $-\bar s/2$.
The checker verifies the counts for every possible sum $s$. The
first three rows give $89\cdot24+992\cdot6+440=8528$.

This also gives an exact smaller description of the search problem.
Assign a subset $S_i\subseteq U$ to each group $i$, with representative
$(a_i,b_i)$. For any two different groups and any $g\in S_i$, $k\in S_j$,
require
$$
 |1+\bar g (h(a_i,a_j)+h(b_i,b_j))k|^2>1.
$$
The maximum of $\sum_i |S_i|$ is exactly $\alpha$. Within one group
there are no edges.

## The partial assignment and its exact extension bound

The roots are ordered lexicographically within each of the two
sectors in the construction, signed coordinate pairs first. Number
them from zero, and encode the pair of indices $(i,j)$ by $240i+j$.
The [witness file](e8_independent.txt) lists 1,338 distinct indices.
The program checks all 894,453 unordered pairs.

Let $W$ be this independent set and $e$ the root of index 54, namely
$(0,0,0,0,0,0,-1,-1)$. Define
$$
             L=\{(a,b)\in W: |h(e,b)|^2=2\}.
$$
There are 776 points in $L$. Write $N(A)$ for the set of vertices
adjacent to at least one vertex of $A$. Delete $L$ and $N(L)$
from the full graph. The remaining graph $R$ has 992 vertices and
4,470 edges. The set $W\setminus L$ gives an independent 562-set in $R$.

It suffices to prescribe a much smaller subset $F\subset L$. Its 59
indices are listed in the [Python verifier](e8_pair.py) as `FIXED`.
The verifier computes both neighborhoods and finds

$$
 |N(L)|=55832,\qquad |N(L)\setminus N(F)|=684.
$$

It constructs a matching from all 684 vertices of
$N(L)\setminus N(F)$ into $L\setminus F$, then checks every matched
pair for adjacency and checks that the endpoints are distinct.

Let $I$ be any independent set containing $F$. It avoids $N(F)$.
Every vertex of $I$ in $N(L)$ therefore costs a distinct omitted
vertex of $L$, namely its matched neighbor. Hence

$$
    |I\cap(L\cup N(L))|\le776,\qquad |I|\le776+\alpha(R).
$$

There is no restriction on how $I$ meets the other 717 members
of $L$. It remains to prove $\alpha(R)\le562$.

The [decision procedure](e8_extension.cpp) exhausts the alternative
that 563 vertices could be chosen. Its reductions on the current graph
are as follows.

* A vertex of degree at most one belongs to some maximum independent
  set, by replacing its only neighbor if necessary. Take it and delete
  its closed neighborhood. This argument also works for a degree-two
  vertex whose two neighbors are adjacent.
* If the neighbors $a,b$ of a degree-two vertex $i$ are nonadjacent,
  replace the triple by one vertex with the union of the external
  neighbors of $a,b$. Reduce the required size by one. Selecting the
  new vertex corresponds to selecting both $a,b$, and omitting it to
  selecting $i$. Any solution selecting just one of $a,b$ may instead
  take $i$, so this is exact.
* If adjacent vertices $i,j$ satisfy $N[i]\subseteq N[j]$ for closed
  neighborhoods, a solution taking $j$ can take $i$ in its place.
  Delete $j$. The code tries this only for $i$ of degree at most five.
* A partition into cliques gives an upper bound equal to the number
  of cliques. If that bound is too small, discard the branch.
  Otherwise branch on including or excluding a vertex of maximum degree.

There is no node or time cutoff. The run visited 28,363 nodes and
excluded 563. Thus every independent set of size at least 1,339
must omit a member of $F$. Extending this conclusion to arbitrary
independent sets would need a new argument. In particular there is
no assumption that every optimum can be moved to contain $F$.

The [three-point calculation](e8_moments.md) explains a further
limitation. The specified relaxation is feasible at cardinality 1,340.
It cannot decide whether such a set exists.

## Two smaller sections in dimensions 30 and 22

Write $\mathbb C_u=\operatorname{span}_{\mathbb R}\{1,u\}$ for
$u=i,j$. Let $A=X\cap\mathbb C_i^2$ and $B=X\cap\mathbb C_u^2$.
Each consists of the 24 signed coordinate pairs in its four real
coordinates. The 576 points obtained from $A\times B$ still have
diameter $\sqrt{48}/5$, since each factor has orthogonal pairs.
The [section verifier](e8_sections.py) checks every pair.

| Plane for $B$ | Affine dimension | Diameter edges | Verified colors |
|---|---:|---:|---:|
| $\mathbb C_j$ | 30 | 30,528 | 16 |
| $\mathbb C_i$ | 22 | 63,360 | 20 |

To see the dimensions, omit the common denominator 5. The last
column contributes $4+4$ variable real coordinates. Each of the
two diagonal blocks $aa^*,bb^*$ contributes three after fixing
the trace. Indeed the roots supported on one quaternionic
coordinate give opposite diagonal differences, while roots with
one sign in each coordinate realize off-diagonal entries
$\pm1,\pm i$ or $\pm1,\pm u$ respectively, with equal diagonal.
The block $ab^*$ spans four copies of the real span of
$\mathbb C_i\overline{\mathbb C_u}$ by bilinearity, since both
root sets span their four-dimensional spaces. This gives 16
coordinates for $u=j$ and eight for $u=i$.

These contributions add. Averaging over the independent changes of
sign of $a,b$ isolates the diagonal blocks, which can be varied
independently. The three other sign averages, weighted by the first
sign, the second sign and their product, isolate $a,b,ab^*$ in the
linear space of differences. This proves both affine dimension claims.

### The 16-coloring in dimension 30

Assign each $a=\epsilon e_r+\eta e_s$ with $r<s$ to the signed axis
$\epsilon e_r$ if $\epsilon=\eta$, and to $\eta e_s$ otherwise.
This partitions $A$ into eight triples. For a fixed signed axis there
is exactly one partner sign for each of the other three axes. Thus
two different roots in a triple have real inner product one.

Use the triple of $a$ and the sign of the first nonzero entry of $b$
as the color of $(a,b)$. If $(a,b),(c,d)$ have the same color,
then $d\ne-b$ and $\operatorname{Re}h(b,d)\ge-1$ by integrality.
When $a=c$, the real part of $1+h(a,c)+h(b,d)$ is at least two.
Otherwise $h(a,c)=1\pm i$ by the pairing table and membership in
$\mathbb C_i$. The $i$ component cannot cancel because
$h(b,d)\in\mathbb C_j$. The real part is at least one, so the
squared norm is at least two. Both cases exclude a diameter pair.

In dimension 22 the imaginary components can cancel. The verifier
instead supplies a $24\times24$ array with entries A through T
and checks that every diameter edge has distinct letters.

## Reproduction

From the repository root, with Python 3 and a C++17 compiler, run

~~~sh
work=$(mktemp -d)
python3 -B notes/research/e8_pair.py --residual "$work/residual"
c++ -std=c++17 -O3 notes/research/e8_extension.cpp -o "$work/extension"
"$work/extension" < "$work/residual"
~~~

For the geometry, the independent set and the two smaller colorings, run
~~~sh
python3 -B notes/research/e8_pair.py
python3 -B notes/research/e8_sections.py
~~~
All arithmetic in these checks is integer arithmetic. The files are
separate from the Lean proof in dimension 44.
