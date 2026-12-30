# Verification

This directory is the Lake root for two libraries. Both use Lean 4.35.0.
The [revised real manuscript](../manuscript/finite44.pdf) begins with a
quantitative point count and gives the original existence result as
Theorem 2. See the [section-by-section index](Hexagon.md) for the statements
in all eleven sections and the appendix.

## Unconditional Euclidean obstruction

[`finite_dim_44_rational`](FiniteBorsuk/Rational44.lean) gives a finite
set in Euclidean dimension 44 with rational coordinates and diameter
$\sqrt 2$. Even allowing overlap, 45 sets of smaller diameter cannot
cover it. First, `RealSharp.integer_family` combines finite transfer
with the cap bound to choose distinct rational lines satisfying
$45\,i(V)<|V|$. Summing over the color classes forces a monochromatic
orthogonal pair. The [rational projector](FiniteBorsuk/RationalMetric.lean)
then gives the Euclidean statement. This argument gives no upper bound
on the size or height of the family.

[CounterexampleAudit.lean](CounterexampleAudit.lean) checks the rational
conclusion, the original theorem, and the extension to every dimension
$44+k$. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

~~~sh
lake build FiniteBorsuk.Rational44 FiniteBorsuk.Finite44
lake env lean -DwarningAsError=true CounterexampleAudit.lean
~~~

## Theorem 1 at the specified height

[HeightConclusions](FiniteBorsuk/HeightConclusions.lean) proves the point
count and exhibits an injective function from $\operatorname{Fin}(10^{16\,000\,000})$
to real Euclidean 44-space. The theorem states rationality, cardinality,
diameter, the cover obstruction and the forbidden diameter subgraph.
[TheoremOneAudit](TheoremOneAudit.lean) checks these statements and their
axioms. The [audit transcript](../notes/audit/theorem-one-lean.txt)
also contains the [normalized size interval](FiniteBorsuk/HeightDecimalCount.lean). The [published PDF, page 20](https://hexagonmath.org/pdf/2612.08623v2#page=20)
describes the [earlier verification at submission](https://github.com/sashakolpakov/borsuk-finite/tree/4a010f11412a6c008cb9b5518a9cc72be7f47253/verification).
The [proof notes](../notes/audit/real-v2-lean.md) explain the alternative
arguments used in the current development.

~~~sh
lake build FiniteBorsuk.HeightDecimalCount
lake env lean -DwarningAsError=true TheoremOneAudit.lean
~~~

| Published assertion | Lean result | Hypotheses for the published data |
| --- | --- | --- |
| $10^{35\,500\,000}<n<10^{36\,000\,000}$ | [`Paper.size`](PointCount/Paper.lean) | None |
| At most $10^{400}N^{90}$ forbidden twenty-element supports | [`Paper.bipartite`](PointCount/Paper.lean) | None |
| The list of rational matrix tuples has no duplicates and satisfies exactly the membership conditions | [`Paper.points_nodup`, `Paper.membership`, `Paper.lies_in_variety`](PointCount.lean) | None |
| Each tuple yields $m$ distinct rational points in dimension 44, every 45-coloring contains a diameter pair, and no $K_{10,10}$ occurs at the diameter | [`Paper.geometry`](PointCount.lean) | Membership of the tuple |
| Upper bound $(n)_m$ on the number of tuples | [`Paper.upper_bound`](PointCount.lean) | None |
| The number of ordered tuples equals $m!$ times the size of an explicit rational basis | [`Paper.algebra_count`](PointCount.lean) | None |
| Strict lower bound $(1-10^{-1000})(n)_m$ and the obstruction for the full sieve | [`Height.point_count`, `Height.full_obstruction`](FiniteBorsuk/HeightConclusions.lean) | None |

Here `Paper` is the namespace `PointCount.Paper`. The modulus, two residue
vectors, $N=10^{4\,000\,000}$ and $m=10^{16\,000\,000}$ are fixed in these statements.

### How the numerical count is proved

For each subset $C$ of at least $(1/45-10^{-7})n$ representatives, write
$E(C)$ for its ordered perpendicular pairs and $D=128M^2$. The theorem
[`Height.height_edges`](FiniteBorsuk/HeightProof.lean) supplies $R\le10^{72\,000}$
and $a\le10^{950\,000}$ such that

$$
N^{16}\le10^{31}D^2R^5a^8E(C).
$$

This is the manuscript's induced edge bound with $a=1/s$.
[`Paper.edges_of_grid`](PointCount/Centers.lean) reduces it to estimates on
the grid cells, partnered centers and local counts. Lean proves the
single-step and sixteen-step inequalities, selects disjoint first
supports, checks the powers and sums the local errors. The real-variable
proofs in [HeightAggregate](FiniteBorsuk/HeightAggregate.lean) construct a
good scale from a lower bound on the final mass. [HeightTerminal](FiniteBorsuk/HeightTerminal.lean)
identifies this mass exactly for a trimmed subset. [HeightBands](FiniteBorsuk/HeightBands.lean)
bounds the loss near the two boundary spheres. [HeightPopulation](FiniteBorsuk/HeightPopulation.lean)
bounds the loss from common prime divisors in the actual sieve.
[HeightInitial](FiniteBorsuk/HeightInitial.lean) proves the lower bound
on the final mass and the good-center lemma for **every** sublist of
the published sieve above the cutoff. [HeightReduction](FiniteBorsuk/HeightReduction.lean)
uses the actual order-nine cap bound and the packing argument. The
[proof of `Height.local_bounds`](FiniteBorsuk/HeightProof.lean) supplies
the [local estimates](PointCount/LocalCount.lean) on each pair of
perpendicular good centers of equal norm in a single prefix.

The [incidence measure](FiniteBorsuk/HeightIncidenceLaw.lean) has a
[Fourier representation](FiniteBorsuk/HeightIncidenceFourier.lean).
[HeightIncidenceSlices](FiniteBorsuk/HeightIncidenceSlices.lean) verifies
the two marginal identities used in [HeightPrincipal](FiniteBorsuk/HeightPrincipal.lean).
[HeightSurvival](FiniteBorsuk/HeightSurvival.lean) proves the lower bound on
the incidence integral of the cell means. [HeightFineGrid](FiniteBorsuk/HeightFineGrid.lean)
checks these means against the hypotheses of the
[cube smoothing theorem](FiniteBorsuk/HeightArcCubes.lean).
[HeightArcSpace](FiniteBorsuk/HeightArcSpace.lean) proves the localized
Fourier tail and first moment estimates in the original coordinates.
[HeightMainTerm](FiniteBorsuk/HeightMainTerm.lean) proves the lower
bound for the principal integral with the exact child residue means
of the two local lists. The bound holds for every pair of good
centers in the same prefix, at equal norm and right angles.

[HeightGroupEstimate](FiniteBorsuk/HeightGroupEstimate.lean) compares
this principal term to the actual count of ordered perpendicular pairs.
[HeightProof](FiniteBorsuk/HeightProof.lean) checks all eleven inequalities
and applies the packing and selection theorems. The standalone
[PointCount](PointCount.lean) library isolates the finite counting
argument from the analytic proof of its input.

### Details of the formal proof

* [SieveData](PointCount/SieveData.lean) checks the literal integers in
  [sieve44.json](exact/sieve44.json) by kernel reduction. The [data check](exact/sieve_lean.py)
  enforces byte agreement. [Sieve](PointCount/Sieve.lean) enumerates the
  primitive integer annulus, proves the coordinate bounds and identifies
  distinct lines. [Shift](PointCount/Shift.lean), [Coprime](PointCount/Coprime.lean),
  [SieveLower](PointCount/SieveLower.lean) and [SieveUpper](PointCount/SieveUpper.lean)
  prove the size bounds by two modular corrections and a coprime pair.
* [PrefixSieve](PointCount/PrefixSieve.lean) identifies the paper's
  modular chart with the sieve predicate and characterizes collisions.
  [PrefixTotals](PointCount/PrefixTotals.lean) proves that each chart
  output has $2^7$ preimages modulo $M$. For $0\le i\le16$ and $R=J^i$,
  every translated grid of side $Mt$ contains exactly
  $(Mt)^9/(128M^2R^7)$ vectors in each prescribed prefix. This counts
  residue classes before trimming and removal of nonprimitive vectors.
* [PrefixKernel](PointCount/PrefixKernel.lean) identifies divisibility
  of the inner product by $R^2 J$ with the support of the arithmetic
  kernel for lifts with a common prefix. [PrefixMeans](PointCount/PrefixMeans.lean)
  computes its row and column means, which coincide and are at least
  $1/2$. The proof uses the actual null vectors checked in
  [PrefixKernelData](PointCount/PrefixKernelData.lean).
* [Bipartite](PointCount/Bipartite.lean) counts supports directly by
  decimal residue classes and generators of the two spans. It establishes
  the upper bound used in sampling. The asymptotic for labeled copies is
  a separate result in the paper.
* [Records](PointCount/Records.lean) constructs and replays the greedy
  records on a finite graph. [Tails](PointCount/Tails.lean) proves exact
  factorial moments for sampling without replacement.
  [Amplification](PointCount/Amplification.lean) and
  [Sampling](PointCount/Sampling.lean) sum over records of size at most
  $10^{-40}m$. They use a moment of order $10^{-8}m$ to bound the
  independent-set loss by $10^{-2000}$. [Density](PointCount/Density.lean)
  derives the record budget from the edge estimate.
* [Occurrences](PointCount/Occurrences.lean), [BicliqueLoss](PointCount/BicliqueLoss.lean),
  [Selection](PointCount/Selection.lean) and [Count](PointCount/Count.lean)
  handle the second sampling loss, the strict surviving fraction and the
  conditional-expectation argument.
* [TupleTests](PointCount/TupleTests.lean) proves both directions of the
  cleared polynomial tests. [Projector](PointCount/Projector.lean) and
  [Variety](PointCount/Variety.lean) transport the count to rational
  trace-one symmetric idempotents. [Coordinates](PointCount/Coordinates.lean)
  gives the rational coordinates and the squared distance as an actual sum
  over 44 positions.
* [BooleanCount](PointCount/BooleanCount.lean) proves the Boolean trace,
  inclusion–exclusion and the factor of $m!$. [Quotient](PointCount/Quotient.lean)
  constructs the quotient from polynomial expressions and the generated
  relations. Evaluation and interpolation identify it with a product of
  copies of $\mathbb Q$. [PointAlgebra](PointCount/PointAlgebra.lean) preserves
  the ordered bipartitions in the manuscript’s polynomial and proves the
  count with all multiplicities included.
* [Scales](PointCount/Scales.lean), [Truncation](PointCount/Truncation.lean),
  [Packing](PointCount/Packing.lean), [LocalCount](PointCount/LocalCount.lean)
  and [Analysis](PointCount/Analysis.lean) implement the reductions from
  the local estimates.

### Other statements

[RationalSamples](FiniteBorsuk/RationalSamples.lean) proves that every
surviving sample gives exactly $m$ rational points in Euclidean space,
with diameter $\sqrt 2$, no cover by 45 sets of smaller diameter and no
$K_{10,10}$ in its diameter graph. Membership in the list of surviving
samples is the sole premise here. [`Height.selected_sample`](FiniteBorsuk/HeightConclusions.lean)
proves that membership for the [deterministic selector](FiniteBorsuk/HeightSelector.lean).

[WeightedLaw](FiniteBorsuk/WeightedLaw.lean) proves the Section 10 bound
$n>62\,000\,000\,000\,000$ from the hypotheses on distinct lines,
nonnegative weights of total mass one and the strict independence
threshold. [WeightedGeometry](FiniteBorsuk/WeightedGeometry.lean)
constructs the seven-dimensional flats and proves the basis argument.
[WeightedSlice](FiniteBorsuk/WeightedSlice.lean) integrates the required
events in the unit ball. The scores are homogeneous, so this gives the
same comparisons as on the sphere. [WeightedIntegrals](FiniteBorsuk/WeightedIntegrals.lean)
uses rational bounds sufficient for the stated conclusion. The result
only applies to examples using the independence threshold.

[PaperAudit](PaperAudit.lean) checks both statements and their
[axiom dependencies](../notes/audit/weighted-and-sample-lean.txt).

~~~sh
lake build FiniteBorsuk.RationalSamples FiniteBorsuk.WeightedLaw
lake env lean -DwarningAsError=true PaperAudit.lean
~~~

For general order $n\ge 7$, [RealSharpLines](FiniteBorsuk/RealSharpLines.lean)
defines the independence ratios on families of distinct rational lines.
[RealSharpGrid](FiniteBorsuk/RealSharpGrid.lean) counts the annular grids
and [RealSharpSieve](FiniteBorsuk/RealSharpSieve.lean) controls losses when
passing to primitive vectors. [RealSharpCombine](FiniteBorsuk/RealSharpCombine.lean)
deduces the upper bound on the infimum from the marked transfer estimates.
[RealSharpTransfer](FiniteBorsuk/RealSharpTransfer.lean) supplies the
estimates and proves `RealSharp.finite_transfer`. For every $n\ge 7$,
the infimum of the finite ratios equals the supremum of the spherical
measures of measurable independent sets.
[RealSharpMesh](FiniteBorsuk/RealSharpMesh.lean) proves the translated mesh
limit and [RealSharpTensor](FiniteBorsuk/RealSharpTensor.lean) proves the
bilinear integral estimate used for cancellation.
[RealSharpAveraging](FiniteBorsuk/RealSharpAveraging.lean) proves the
reverse inequality by random rotation, derives the fractional coloring
identity from transfer and constructs simultaneous weak limits for the
color classes. [RealSharpLaws](FiniteBorsuk/RealSharpLaws.lean) and
[RealSharpDual](FiniteBorsuk/RealSharpDual.lean) provide the polar and
arithmetic measures and the character estimate. The weak convergence
of the grids and the bound on the major arcs are in
[RealSharpRiemann](FiniteBorsuk/RealSharpRiemann.lean) and
[RealSharpMajor](FiniteBorsuk/RealSharpMajor.lean). [RealSharpCover](FiniteBorsuk/RealSharpCover.lean)
proves the fractional and ordinary coloring consequences, including the
equivalence with a measurable independent cover up to a null set.

[BicliqueAsymptotic](FiniteBorsuk/BicliqueAsymptotic.lean) proves
`Biclique.bipcount`, the uniform upper bound for complete bipartite
configurations and the asymptotic with positive leading coefficient.
[RealSharpRates](FiniteBorsuk/RealSharpRates.lean) proves the
three growth-rate assertions in the coloring corollary and the eventual
bound $1.6325^{\sqrt d}<f_{\mathrm{fin}}(d)$. It includes the
equivalence between the coloring formulation and covering by sets of
smaller diameter. The separate algebraic description of the irreducible
components and the full cap appendix remain open.

### Reproducing the checks

Run these commands from `verification/`.

~~~sh
lake --wfail build PointCount
lake env lean -DwarningAsError=true PointCountAudit.lean
lake env leanchecker -v PointCount
~~~

[PointCountAudit.lean](PointCountAudit.lean) checks all imported theorem
and axiom declarations in the quantitative library against the same
three-axiom list as the original audit. The last command replays each
compiled proof through the kernel.

## Full project

[FiniteBorsuk](FiniteBorsuk.lean) contains the original real,
quaternionic and matrix arguments. The build uses mathlib 4.35.0.
The [exact arithmetic checks](exact/README.md) use Python 3.10 or later
and its standard library. Their README lists all six commands run in CI.

~~~sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean AxiomAudit.lean
lake env lean -DwarningAsError=true CounterexampleAudit.lean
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
