# Verification

This directory is the Lake root for two libraries. Both use Lean 4.35.0.
The [revised real manuscript](../manuscript/finite44.pdf) begins with a
quantitative point count and gives the original existence result as
Theorem 2.

## Point count in Theorem 1

[PointCount](PointCount.lean) uses Lean's standard library. Its two main
conclusions have different hypotheses.

* [`PointCount.rational_count`](PointCount/Rational.lean) proves the
  strict lower bound $(1-10^{-1000})(n)_m$ and upper bound $(n)_m$
  for ordered tuples. The inputs include a duplicate-free list with
  $n\ge10^{35\,500\,000}$, $m\le10^{16\,000\,000}$, at most
  $10^{400}(10^{4\,000\,000})^{90}$ forbidden bipartite supports, and
  record events covering all samples with an independent
  $\lceil m/45\rceil$-set. Their total incidence count must be at most
  $10^{-2000}\binom{n}{m}$. The proof derives the second loss, from
  the bipartite supports, by counting subsets without replacement.
* [`PointCount.tuple_geometry`](PointCount.lean) applies to every counted
  tuple of positive length from nonzero representatives of distinct lines.
  After clearing denominators it proves distinctness of the images,
  squared distances at most two, a pair at squared distance two in a
  single color of every 45-coloring, and exclusion of $K_{10,10}$.

The proof that the specific height sieve supplies these inputs remains
in the paper. In particular the grid and Fourier estimates, the construction
and mass bound for the record events, and the count in the full ball
remain to be formalized. The finite trace calculation uses the basis
of Boolean points. The isomorphism with the polynomial quotient over
$\mathbb Q$ and the weighted lower bound are proved in the manuscript.

| Source | Verified step |
| --- | --- |
| [Configuration](PointCount/Configuration.lean) | The three cleared polynomial tests imply distinct lines, no proper 45-coloring and no complete bipartite subgraph with ten vertices on each side. |
| [Geometry](PointCount/Geometry.lean) | The 44 coordinate labels and the rational distance identity with denominators cleared. |
| [BooleanCount](PointCount/BooleanCount.lean) | Fixed-size subsets, monomial traces, inclusion–exclusion, idempotent masks and the factor of $m!$ for ordered tuples. |
| [Truncation](PointCount/Truncation.lean) | The sixteen-step telescoping argument, exact cap comparison and sum of errors under the stated local estimates. |
| [Falling](PointCount/Falling.lean) and [Occurrences](PointCount/Occurrences.lean) | Falling factorial and the upper bound $(m/n)^k$ on the fraction of samples containing a fixed $k$-set. |
| [BicliqueLoss](PointCount/BicliqueLoss.lean) and [Count](PointCount/Count.lean) | The exponent comparison and the conditional bounds for two families of forbidden supports. |
| [Selection](PointCount/Selection.lean) | Union bound, strict surviving fraction, and a deterministic conditional-expectation selector assuming separating decisions. |
| [Rational](PointCount/Rational.lean) | Specialization to the two types of forbidden supports on integer representatives in nine dimensions. |

To check these proofs and their axioms, run from `verification/`.

~~~sh
lake --wfail build PointCount
lake env lean -DwarningAsError=true PointCountAudit.lean
lake env leanchecker -v PointCount
~~~

[PointCountAudit.lean](PointCountAudit.lean) prints the hypotheses of the
main theorems. It checks every theorem and axiom declaration from the
eleven modules against the same three-axiom list as the original audit.
The [saved report](../notes/point-count-lean.txt) gives the complete types.
The final command replays the compiled proofs through the kernel.

## Full project

[FiniteBorsuk](FiniteBorsuk.lean) contains the original real,
quaternionic and matrix arguments. The build uses mathlib 4.35.0.
The [exact arithmetic checks](exact/README.md) use Python 3.10 or later
and its standard library. Their README lists all five commands run in CI.

~~~sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean AxiomAudit.lean
lake env lean -DwarningAsError=true PointCountAudit.lean
~~~

For the quaternionic dimension-44 theorem alone, after building the project, run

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
LEAN_NUM_THREADS=1 lake env leanchecker -v Reduction Quaternionic FiniteBorsuk LeanShadow PointCount
~~~

[check.py](exact/check.py) evaluates both cap fractions exactly and checks
local formulas on deterministic samples at all primes through 31.
It also constructs the Kronecker and Gram matrices for all 16 binary
bilinear forms with $u=2$ and $t=1$. Each has rank 30 by rational
elimination. These calculations do not establish the limiting arguments.

## Original existence and asymptotic results

The entry point for the Lake project is [FiniteBorsuk.lean](FiniteBorsuk.lean).
[AxiomAudit.lean](AxiomAudit.lean) prints the signatures of the main results and checks every theorem declaration imported from this project
and the vendored cap library against an allowlist of propositional
extensionality, classical choice and quotient soundness. Hypotheses are
visible in theorem types, so a clean axiom audit does not discharge them.

[Read the audit output](../notes/audit/lean.txt) for the theorem types and any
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
$C q^{-7/3}(1+|t|)^{-3/2}$. The [real audit](../notes/audit/real.md) and
[calculation of constants](../notes/audit/real-inputs.md) explain these choices.
The Lean proof covers the existence theorem in the
[original paper](../manuscript/hexagon-v1/published.pdf). The general
transfer equality for all orders and the quantitative count in the
[revision](../manuscript/finite44.pdf) remain mathematical arguments.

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
The [quaternionic audit](../notes/audit/quaternionic.md) explains the constants.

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
The [audit](../notes/audit/lean.txt) prints its definition. The resulting finite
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
