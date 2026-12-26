# The finite Borsuk problem

**Lean proves that a finite subset of Euclidean 44-space requires at least
52 parts of strictly smaller diameter.** The [theorem](FiniteBorsuk/Finite52.lean)
allows the 51 proposed pieces to overlap. More generally, it proves
$b_{\mathrm{fin}}(d)\ge d+8$ for every integer $d\ge44$.

The previous finite benchmark located in the [priority search](audit/README.md)
was [Grinsztajn's 321-point example in dimension 63](https://github.com/maaxgrin/borsuk-63-counterexample).
The proof in dimension 44 is an existence proof. It gives no usable
point count. The [quaternionic manuscript](quaternionic.pdf) gives the
proof of the 52-part bound. For the [matrix result](matrices.pdf), Lean now proves
the [entire implication](FiniteBorsuk/MatrixFinal.lean) from
[Korsky’s Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5) to
the finite bound $\log b_{\mathrm{fin}}(d)\ge d^{1/2+\delta}$ for some
$\delta>0$ and every sufficiently large $d$. The singular-value
estimate in that lemma remains the [sole external hypothesis](audit/matrices.md).

The [complex projective draft](complex.pdf) gives
$b_{\mathrm{fin}}(48+k)\ge65+k$ using Gaussian integers.
This proof is mathematical and has no Lean verification yet.
The [lower-dimensional investigations](research/README.md)
include [57,600 explicit points in dimension 42](research/e8_pair.md).
Whether they require at least 44 colors is open. The smallest dimension
with a counterexample in this repository remains 44.

The separate real projector paper, proving a 46-part lower bound,
appeared on Hexagon on 26 December 2026.
Read [the paper](https://hexagonmath.org/abs/2612.08623v1) or download
the [published PDF](https://hexagonmath.org/pdf/2612.08623v1) and
[TeX source](https://hexagonmath.org/src/2612.08623v1).
The [publication record](audit/finite44-hexagon.json) identifies the
submitted revision and file hashes.

Here $b_{\mathrm{fin}}(d)$
is the largest number of parts of strictly smaller diameter needed
by a finite set of positive diameter in Euclidean dimension $d$.

| Manuscript | Result | What the proof uses |
| --- | --- | --- |
| [Real projectors](finite44.pdf) · [source](finite44.tex) | $b_{\mathrm{fin}}(44+k)\ge46+k$. For $n\ge7$, distinct rational lines in $\mathbb R^n$ attain the measurable independence ratio in the limit | A separate scalar proof, with no quaternionic approximation step |
| [Quaternionic projectors](quaternionic.pdf) · [source](quaternionic.tex) | $b_{\mathrm{fin}}(44+k)\ge52+k$ for every integer $k\ge0$ | Orthogonality of lines in $\mathbb H^5$, the Hurwitz order and a projective cap bound proved in the appendix |
| [Complex projectors](complex.pdf) · [source](complex.tex) | $b_{\mathrm{fin}}(n^2-1+k)\ge 2^{n-1}+1+k$ for $n\ge5$, $k\ge0$ | Separate residue estimates for a Gaussian denominator and its conjugate, followed by equality in the complex cap bound |
| [Matrix pairings](matrices.pdf) · [source](matrices.tex) | $\log b_{\mathrm{fin}}(d)\ge d^{1/2+\delta}$ for an absolute $\delta>0$ and all sufficiently large $d$ | The transfer theorem in this draft and the matrix construction in [Korsky, Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5) |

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
The [complex paper](complex.pdf) transfers a hypothetical 64-coloring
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

Start with the scalar paper for the simplest transfer proof. Then
read Sections 2–6 of the quaternionic paper before Section 7. The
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

The last paragraph of Section 7 specifies the family of finite
configurations. The proof gives no practical point count or list of
coordinates. Appendix A of the quaternionic paper gives the direct compact cap
argument used in Lean. Its Appendix B and the real paper share a
[general projective argument](cap-proof.tex)
adapting the rank-one argument of [Nowicki and Eve, pp. 17–21](https://doi.org/10.5281/zenodo.25199613)
and [Ibiapina et al.](https://arxiv.org/abs/2610.27523).
The matrix paper uses Korsky's singular value theorem as an external
input. That theorem has not been independently verified here.

## Reproduction

Run the following commands from this directory. Python needs only
the standard library. Lean and mathlib are pinned to 4.35.0.

~~~sh
python3 -B check.py
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean AxiomAudit.lean
~~~

For the dimension-44 theorem alone, after building the project, run

~~~sh
lake env lean --stdin <<'LEAN'
import FiniteBorsuk.Finite52
#check FiniteBorsuk.finite_dim_44_52
#print axioms FiniteBorsuk.finite_dim_44_52
#print axioms FiniteBorsuk.finite_borsuk_52
#check FiniteBorsuk.finite_borsuk_plus_eight
#print axioms FiniteBorsuk.finite_borsuk_plus_eight
LEAN
~~~

For a slower kernel replay of the compiled project and its vendored
library, use Lean's checker after the build.

~~~sh
LEAN_NUM_THREADS=1 lake env leanchecker -v Reduction Quaternionic FiniteBorsuk LeanShadow
~~~

[check.py](check.py) evaluates both cap fractions exactly and checks
local formulas on deterministic samples at all primes through 31.
It also constructs the Kronecker and Gram matrices for all 16 binary
bilinear forms with $u=2$ and $t=1$. Each has rank 30 by rational
elimination. These calculations do not establish the limiting arguments.

## What Lean proves

The entry point is [FiniteBorsuk.lean](FiniteBorsuk.lean).
[AxiomAudit.lean](AxiomAudit.lean) prints the signatures of the main results and checks every theorem declaration imported from this project
and the vendored cap library against an allowlist of propositional
extensionality, classical choice and quotient soundness. Hypotheses are
visible in theorem types, so a clean axiom audit does not discharge them.

[Read the audit output](audit/lean.txt) for the theorem types and any
remaining hypotheses. The earlier real proof is in [the code at
ec2e202](https://github.com/sashakolpakov/borsuk-finite/tree/ec2e202aa76b6d8e5eb7ce126b3865aad1166fbe). The [automated build](https://github.com/sashakolpakov/borsuk-finite/actions/workflows/lean.yml)
reruns the Python checks, Lean compilation and axiom audit on proof changes.

### Real lines

[Finite44.lean](FiniteBorsuk/Finite44.lean) proves `finite_dim_44` and
`finite_borsuk`. The first statement spells out the set, its diameter
and the impossible cover in standard mathlib notation. The second adds
$k$ dimensions and $k$ required parts. Neither has an analytic assumption.

[RealNine](FiniteBorsuk/RealNine.lean) isolates three intermediate
statements. The table shows where each is proved.

| Statement | Lean proof |
| --- | --- |
| `Riemann` | [RealRiemann](FiniteBorsuk/RealRiemann.lean) identifies the weak limit of the congruence-filtered grids at each fixed precision. |
| `Major` | [RealMajor](FiniteBorsuk/RealMajor.lean) bounds the Fourier integral uniformly over the lifted laws, the final law and all measurable markings. |
| `Formula` | [RealMoment](FiniteBorsuk/RealMoment.lean) and [Finite44](FiniteBorsuk/Finite44.lean) combine [angular averaging](FiniteBorsuk/RealAngular.lean) with [Fourier inversion](FiniteBorsuk/RealInversion.lean) for every arithmetic character. |

Lean takes $N=16M_j(r+1)$ to bound the size of each list at fixed
precision. For the second limit it combines two separate Fourier
bounds to get the integrable estimate
$C q^{-7/3}(1+|t|)^{-3/2}$. The [real audit](audit/real.md) and
[calculation of constants](audit/real-inputs.md) explain these choices.
The formal proof treats the Borsuk bound. It does not establish every
statement in the manuscript about distinct rational lines in general
order or give a practical list of points.

### Quaternionic lines

[HurwitzEquality](FiniteBorsuk/HurwitzEquality.lean) proves an **unconditional
equality** in quaternionic dimension five. For a finite nonempty set $V$
of nonzero integral vectors, let $i(V)$ be the largest size of a subset
with no orthogonal pair. Then

$$
\inf_V \frac{i(V)}{|V|} =
\sup\{\sigma(E) : E\subset S^{19}\text{ measurable with no orthogonal pair}\}.
$$

Here $\sigma$ is uniform probability. Orthogonality uses the quaternionic
Hermitian form. The vectors in $V$ are distinct, and different vectors
may represent the same line. The proof of `sharp_transfer` takes the
supremum over compact families of lines. The proof of
`measurable_transfer` allows every measurable independent set of unit
vectors. [Haar averaging](FiniteBorsuk/HurwitzAveraging.lean) gives
one direction even for lists of arbitrary nonzero vectors with repetitions.

[HurwitzOptimum](FiniteBorsuk/HurwitzOptimum.lean) proves that the
common value is **$5/256$**. The [open cap](FiniteBorsuk/HurwitzOpenCap.lean)
attains this measure. For the [upper bound](FiniteBorsuk/HurwitzCap.lean),
vary two copies of a fixed compact independent set by mutually dual
linear maps. A logarithmic term in the objective gives a strict
second derivative test even at a stationary point of the area.

[Finite52](FiniteBorsuk/Finite52.lean) applies the
[order-five transfer](FiniteBorsuk/HurwitzOrderFive.lean) with this
cap theorem. The conclusions `finite_dim_44_52` and `finite_borsuk_52`
have no geometric or analytic hypotheses. The theorem
`finite_borsuk_plus_eight` gives the cardinality bound for every
finite indexing type. The strict gap
$51 \cdot 5/256 = 255/256 < 1$ is what lets us pass to a finite list.

Lean constructs the [lattice lists](FiniteBorsuk/HurwitzGrid.lean),
identifies [their limits](FiniteBorsuk/HurwitzMatching.lean), and proves
the [local mass bound](FiniteBorsuk/HurwitzNeighborhood.lean).
[HurwitzGlobalRows](FiniteBorsuk/HurwitzGlobalRows.lean) proves the
row count for every modulus. [HurwitzInversion](FiniteBorsuk/HurwitzInversion.lean)
proves the real Fourier identity for bounded measurable marks, and
[HurwitzFrame](FiniteBorsuk/HurwitzFrame.lean) reduces measurable
zero-incidence sets to the compact cap inequality.
The [quaternionic audit](audit/quaternionic.md) explains the constants.

### Matrix pairings

[MatrixPresentation](FiniteBorsuk/MatrixPresentation.lean) constructs
the integer matrices for every binary bilinear form. For $q=2^u-1$ it
proves positive semidefiniteness and the **exact kernel rank** $(4q^2-2q)^t$.
[MatrixDiameter](FiniteBorsuk/MatrixDiameter.lean) sends all nonzero
matrices with $\ell$ columns to a Euclidean unit sphere in dimension
$(4q^2-2q)^t\ell^2$. Distances are at most $\sqrt 2$, with equality
exactly when every pairing vanishes.

[MatrixIndependent](FiniteBorsuk/MatrixIndependent.lean) proves the
Gaussian bound `gaussian_independent` from the singular-value condition
on the span. For the application, the [numerical conditions](FiniteBorsuk/MatrixOrders.lean)
hold eventually. Every compact independent family in the prescribed
row domain then has Gaussian probability at most $\exp(-r\ell/1048576)$.
Lean proves that [the domain](FiniteBorsuk/MatrixRealBox.lean) has
probability at least $1/2$ when $k>0$ and $\ell\ge256k$.

For $8\mid\ell$ the [split chart](FiniteBorsuk/MatrixSplitChart.lean)
and [its compatible readings](FiniteBorsuk/MatrixSplitEncoder.lean)
give the finite congruence classes. A [finite count](FiniteBorsuk/MatrixSplitCount.lean)
proves [positive mass near the identity](FiniteBorsuk/MatrixSplitMass.lean),
including at even moduli. [MatrixProjection](FiniteBorsuk/MatrixProjection.lean)
reduces the marked incidence identity to real inversion by summing the
finite characters and averaging on residue classes.

Three further steps give the finite conclusion.

1. [Uniform domination](FiniteBorsuk/MatrixShiftRectangle.lean) holds for all moduli. Translating the split chart for even increments preserves the sample law. These increments occur with probability bounded below independently of the modulus.
2. For any two measurable marks with values in $[0,1]$, the [real Fourier integral](FiniteBorsuk/MatrixRealLimit.lean) is the density at zero of their weighted pairing distribution. A [volume comparison](FiniteBorsuk/MatrixTubePositive.lean) proves strict positivity at a collision of density points. Consequently a mark of zero score satisfies the [Gaussian bound](FiniteBorsuk/MatrixWeightedCap.lean).
3. The [correlation](FiniteBorsuk/MatrixCorrelation.lean) is continuous in the group difference. The [finite arithmetic identity](FiniteBorsuk/MatrixDirectFormula.lean) and positive mass near the identity force the score to vanish for almost every slice. This gives the [weighted finite samples](FiniteBorsuk/MatrixDirectStage.lean) and the [bound in every sufficiently large dimension](FiniteBorsuk/MatrixGrowth.lean).

[MatrixKorsky](FiniteBorsuk/MatrixKorsky.lean) proves that the image of
Korsky’s signed block map is exactly the generator span. In
[MatrixFinal](FiniteBorsuk/MatrixFinal.lean), `asymptotic_of_spread`
uses the estimate for one fixed $q$ and all sufficiently large $t$.
The theorem `asymptotic_of_korsky` takes the single hypothesis
`KorskyEstimate`, stated directly for that block map with $t\ge q^{20}$.
The [audit](audit/lean.txt) prints its definition. The resulting finite
set lies on the unit sphere in real Euclidean space and has diameter
$\sqrt2$. The lower bound allows overlapping covers.

The quaternionic and matrix proofs use [dominated convergence](FiniteBorsuk/Dominated.lean)
to obtain integrability of the final marked limit from the uniform
estimate at finite levels. Both use [compact group slices](FiniteBorsuk/GroupSlices.lean).
All three use the [two weak limits](FiniteBorsuk/Transfer.lean).
The dimension-44 arguments include the [real](Reduction.lean)
and [quaternionic](Quaternionic.lean) embeddings and the proof of the
[extra dimensions and colors](FiniteBorsuk/AugmentGeometry.lean).

The real argument uses an adapted [subset of LeanShadow](third_party/LeanShadow/README.md)
under its Apache 2.0 license. Its proof of the real cap theorem differs
from the shared appendix. The order-five proof reuses LeanShadow's
spherical Jacobian and derivative lemmas and proves the quaternionic
cap inequality separately.

## Rebuilding the manuscripts

Keep the shared appendix alongside both projective papers.
For the single-file Hexagon source of [version 1](https://github.com/sashakolpakov/borsuk-finite/tree/a8cb74dae4ceedfe35a20eb86a3a433ecd490498), replace the line
`\input{cap-proof}` in `finite44.tex` with the contents of `cap-proof.tex`,
using a single trailing newline.

~~~sh
for paper in finite44 quaternionic matrices
do
  pdflatex -halt-on-error "$paper.tex"
  pdflatex -halt-on-error "$paper.tex"
done
~~~

Alexander Kolpakov directed the investigation. OpenAI Codex assisted
with proof discovery, checking, formalization and drafting.
