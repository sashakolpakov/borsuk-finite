# Geometry and proof strategy

The claims are for **finite Euclidean sets**. Earlier compact examples
can use the closure of every smaller-diameter part. A finite selection
of points from a compact example can lose that obstruction.
[Glazyrin](https://arxiv.org/pdf/2612.36563#page=1) distinguishes the
finite dimension-63 construction from the compact dimension-9 example
and proves an unrestricted bound of 52 in dimension 44. Our transfer retains enough exact diameter edges in a finite set
to force the same numerical lower bound. None of the papers determines the first dimension of failure.

## Where the Euclidean dimension comes from

In all four constructions the final set lies in ordinary real Euclidean
space. For a finite set, join two points by an edge if they realize
the diameter. A part has smaller diameter exactly when it contains
no edge. This turns the covering problem into a coloring problem.

For a real, complex or quaternionic line choose a unit vector $x$ on it and
put $P_x=xx^*$. This projector is unchanged by the choice of unit
representative. The squared distance is
$\|P_x-P_y\|_F^2=2-2|x^*y|^2$, so perpendicular lines give the longest
distance $\sqrt{2}$. Subtracting $I/n$ puts the projectors in the
real vector space of traceless Hermitian matrices without changing
distances. Count the real diagonal entries, remove one for the trace,
and add the independent entries above the diagonal.

| Lines | Real dimensions after taking projectors | Orthogonality condition | Fraction bound in the continuous problem | Parts forced on some finite set |
| --- | --- | --- | --- | --- |
| $\mathbb R^9$ | $8+\binom{9}{2}=44$ | One real equation | $1-177/(128\sqrt{2})<1/45$ | At least 46 |
| $\mathbb H^5$ | $4+4\binom{5}{2}=44$ | Four real equations | $5/256<1/51$ | At least 52 |
| $\mathbb C^7$ | $6+2\binom{7}{2}=48$ | Two real equations | $1/64$ | At least 65 |

The real bound in the table is the mass of the two caps $|x_1|>1/\sqrt{2}$
on the unit sphere. No perpendicular pair can lie there, since
the squared projections of two orthogonal unit vectors on the
first axis sum to at most one. The cap theorem supplies the hard
reverse inequality for an arbitrary measurable family. The same
argument and its quaternionic cap theorem give the second row.

Independent random sampling almost surely loses every exact
perpendicular pair. In the real and quaternionic cases the lattice transfer preserves enough
pairs that the largest edge-free fraction is still strictly below
$1/45$ or $1/51$, respectively. This is why summing the sizes of
45 or 51 proposed pieces cannot cover the sample.

The complex argument needs an extra step because counting alone forces
64 parts. A measurable cover by 64 independent sets would require each
to attain mass $1/64$. Equality forces each set to be a cap up to
null sets. Their centers would have to be pairwise orthogonal for the
caps to have no positive-measure overlap. Seven is the maximum.
The [complex paper](../manuscript/complex.pdf) transfers a hypothetical 64-coloring
to a measurable cover and rules it out this way.

In the matrix application each input is a real $k\times\ell$ matrix.
A diameter pair must solve all the equations
$\langle A_j,XY^\top\rangle_F=0$. A quadratic map makes the sum of
the squares of these pairings an inner product. Normalization then
gives unit vectors in $\mathbb R^{d_0\ell^2}$, where $d_0$ is the
rank of the kernel matrix. Keeping that rank small relative to the
Gaussian independence estimate is what allows the exponent in the
[conditional large-dimension bound](audit/matrices.md) to exceed $1/2$.

## What the literature search found

Read the [three mathematical reviews and priority search](audit/README.md).
The contribution under review in each case is a transfer to finite families
with exact diameter edges. The search found no previous proof of these
finite conclusions. It cannot certify priority. The matrix
draft was written within days of Korsky's preprint. The reviews are AI-assisted.

## How to check the arguments

Start with the [real paper](../manuscript/finite44.pdf) for the simplest transfer proof. Then
read Sections 2–6 of the [quaternionic paper](../manuscript/quaternionic.pdf) before Section 7. The
general bound in Theorem 1 of that paper alone only treats quaternionic
orders at least 21. Section 7 supplies the different estimates needed at
order five.

1. Fix the congruence conditions first and let the lattice radius tend
   to infinity. The Fourier identity counts exact orthogonal pairs even
   for arbitrarily chosen independent subsets.
2. Increase the congruence precision. The second limit needs a summable
   estimate uniform in this precision. In the quaternionic proof this
   uses the projected residue distribution on one side of the pairing.
3. Condition the nonnegative arithmetic pair measures near the diagonal.
   Their marginals allow approximation of the limiting density by
   functions of finitely many residues. This gives zero real incidence
   within almost every slice. Passing to density points gives an
   independent measurable family.
4. In quaternionic order five the cap mass is $5/256<1/51$.
   Transfer gives a finite list with independent proportion below
   $1/51$. The rank-one projectors have affine dimension at most
   $5+4\binom52-1=44$, and orthogonal pairs are at distance $\sqrt2$.
   The inverse image of a smaller-diameter piece is independent, even
   when the list repeats a point.

The last paragraph of Section 7 of the quaternionic paper specifies the family of finite
configurations. The proof gives no practical point count or list of
coordinates. Appendix A of the quaternionic paper gives the direct compact cap
argument used in Lean. Its Appendix B and the real paper share a
[general projective argument](../manuscript/cap-proof.tex)
adapting the rank-one argument of [Nowicki and Eve, pp. 17–21](https://doi.org/10.5281/zenodo.25199613)
and [Ibiapina et al.](https://arxiv.org/abs/2610.27523).
The matrix paper uses Korsky's singular value theorem as an external
input. That theorem has not been independently verified here.
