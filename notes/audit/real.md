# Audit of the real transfer and the shared cap proof

Reviewed on 26 December 2026 against the research drafts [finite44.tex](../../manuscript/hexagon-v1/finite44.tex) and [cap-proof.tex](../../manuscript/hexagon-v1/cap-proof.tex). This is a mathematical assessment. Lean proves [Theorem 1](../../verification/FiniteBorsuk/Finite44.lean), the finite Borsuk obstruction in every dimension from 44 onward. Theorem 2 on distinct rational lines in arbitrary order and its coloring corollaries have written proofs.

Section and theorem numbers in this review refer to the [archived Hexagon v1 paper](../../manuscript/hexagon-v1/finite44.pdf). The [consolidated manuscript](../../manuscript/finite44.pdf) has a separate revision history.

## What the argument would add

The main question is whether finite configurations retain **exact** orthogonality edges with the full strength of a measurable independence bound. Approximation in the metric alone loses edges. In particular, any finite subset of the real order-four projector example can be rotated off the coordinate hyperplanes and colored by the eight signs modulo simultaneous negation. That proves the distinction matters for this construction. It does not settle whether unrestricted and finite Borsuk numbers differ in any dimension.

* [Grinsztajn's proof note and code](https://github.com/maaxgrin/borsuk-63-counterexample) give the available finite comparison in dimension 63. [OpenAI's example](https://github.com/openai/math/blob/main/lean/docs/156.md) is compact in dimension 9. [Glazyrin, pp. 1–2](https://arxiv.org/pdf/2612.36563#page=1) explicitly distinguishes the two settings. Theorem 1 there already yields 52 in dimension 44 for unrestricted sets. [Korsky, p. 1](https://hexagonmath.org/pdf/2612.04156v1#page=1) identifies the finite question separately.
* [Davies](https://arxiv.org/abs/2610.12301) proves an ordinary-to-measurable transfer for Euclidean distances. [Pokutta](https://lemmata.iol.berlin/three-space-color-bounds/) compares ordinary Euclidean colorings with measurable unit-chord colorings on a sphere. These results do not immediately keep both endpoints in one finite family of rational lines. The Euclidean exponential lower bound in the real draft already follows from Davies and the cap theorem by restricting a measurable coloring to almost every translate of a sphere of radius $1/\sqrt2$.
* [Ibiapina, Gomes, Pio, Belo and Ferreira, Corollary 4.2](https://arxiv.org/pdf/2610.27523#page=23) proves the real double-cap bound. Their Section 4 also treats **measurable** fractional and ordinary coloring parameters. Their [LeanShadow project](https://github.com/allenibiapina/LeanShadow) uses a different argument from the appendix. [Nowicki and Eve](https://doi.org/10.5281/zenodo.25199613) already give the shadow inequality and avoidance consequence. I checked Theorem 10 and Corollary 12 in the [deposited source](https://zenodo.org/api/records/25199613/files/Xyeunxa_Research_Package.zip/content), including the zero-gradient argument. These cap results and the projector metric should be credited as prior ingredients.
* I searched arXiv, Hexagon, the public web and GitHub for combinations of Borsuk, finite counterexamples, dimension 44, rational lines, double-cap, orthogonality, ordinary chromatic number and independence ratio. I found no earlier proof of this exact rational-line transfer or of the finite dimension-44 consequence. This is a bounded search, with uncertain coverage of recent deposits and unindexed work. It cannot certify priority. The two local drafts on order nine over the reals and order five over the quaternions would give **different strengths** at dimension 44, namely 46 and 52. The real result also has a separate application to rational and ordinary spherical orthogonality graphs.

## Attempts to break the real transfer

1. **Normalization and arbitrary subsets** (Section 2). At fixed cylinder mass $\rho>0$, the full-list measure has mass tending to one by residue-class Riemann sums. Its weak limit dominates any sublist limit by testing nonnegative continuous functions. The weak limits are taken on a compact metrizable space. The torus integral vanishes including diagonal pairs because the annulus excludes zero. At $\theta=a/q+\beta$ the interval occupancy bound counts repeated frequencies. In one residue class the unwrapped progression has step $q\beta$ and total length at most $2/q$, hence meets a bounded number of translates of any interval of length $1/N$. The $L^2$ sampling estimate follows by choosing a point below the interval average and integrating the absolute derivative of $|P|^2$. The tensor power gives the claimed bound even for a subset chosen after seeing the lattice. The implied constant depends on $\rho$ and cannot be used unchanged in the second limit.
2. **Tails and order of limits** (Sections 2–3). The $N^2$ factor cancels the Jacobian $d\beta=dt/N^2$. Small arcs are disjoint at fixed $H$ once $N$ is sufficiently large. Overlaps in the complement are harmless after absolute values. For fixed $q,t$ the kernel is continuous on the product. In the second limit the independent shifts $w,w'$ belong to the **dominating law**. The selected density can depend on them. Fixing both shifts leaves $4b\cdot b'$ as the only mixed term. All other phases split across the two variables, so after averaging over fibers of the residue map both functions have absolute value at most one. The normalized Fourier norm at $q'=q/\gcd(q,4)$ is $(q')^{-m/2}\le 2^m q^{-m/2}$ by unimodularity. The [calculation in residue coordinates](real-inputs.md) gives another proof of this bound. Euclidean Plancherel gives $|D|^{-1}|t|^{-n/2}$ in addition to the trivial bound. The majorant is summable since $\varphi(q)\le q$ and $m\ge5$. The bound at $m=4$ would give a divergent comparison and does not prove that case.
3. **Chart and primitivity** (Sections 3 and 5). The split coordinates of the chart are $(1,2b,-2Q(b))$. Equality of chart values is exactly equality of $2b$, so the fiber count at two uses one fewer binary digit per coordinate. The dot against $v$ is one, excluding a common prime divisor at any prescribed prime and also excluding the negative vector when $2^j>2$. For fixed $j$ the tail in removing common divisors is bounded by a constant depending on the cylinder times $\sum_{p>L}p^{-n}$. Taking $L$ to infinity first is essential. A prime greater than $N$ cannot divide every coordinate of a nonzero lattice point of norm at most $N$. Two primitive integral representatives of the same line differ by sign, by Bézout's identity.
4. **Real inversion and arithmetic recovery** (Section 4). For continuous inputs the scalar dot-product density is continuous at zero by dominated convergence in the angular parameter, since both radii lie in $[1/2,1]$. The Jacobian $1/(sr)$ changes each radial exponent from $n-1$ to $n-2$. If $c_n$ is the density of the angular dot product at zero, the constant is $c_n(\int_{1/2}^1 s^{n-2}ds/\int_{1/2}^1 s^{n-1}ds)^2>0$. Bounded marginals and the frequency estimate extend this identity to $L^2$. The finite denominator sum over $q\mid M$ enumerates every character modulo $M$ once. Its value is exactly $M$ times the indicator of the congruence. This avoids any assumption that Fourier terms are individually positive. Use a measurable representative of the density in $[0,1]$. Bounded marginals make the shifted correlations well defined independently of that representative for each fixed shift. Approximation by finite-residue functions then gives continuity at zero.
5. **Local positivity** (Section 4). The revised odd-prime estimate uses translation along two null vectors. It avoids any choice of gradient or estimate of a Gauss sum. The dyadic vector has square $1+1+4+1-7=0$ and pairs to one with $e_6$. Expanding $2Q(2^k(z_0+4w))$ gives $2^{2k+4}(z_0\cdot w+2Q(w))$. The derivative in the sixth direction is odd. Restriction to this coset therefore costs a positive constant independent of precision. The finite counts are detailed below.
6. **Singular incidence and a.e. avoidance** (Sections 4–5). Vanishing of the correlation at zero suffices. No pointwise restriction of an $L^2$ equivalence class to a fixed exceptional fiber is required. For perpendicular density points, the incident mass in a product of radius-$r$ balls is bounded below by a constant times $r^{2n-3}$ in a smooth chart. If an equator meets the second ball, choose one intersection point and cover the intersection by the equatorial ball of chordal radius $2r$ around it. This gives a uniform $O(r^{n-2})$ bound. The first and second defects are each $o(r^{2n-3})$, which rules out such a pair. The two radial weights are equivalent on the annulus. For finitely many colors a common subsequence and common full-measure set of fibers suffice. The resulting measurable independent cover is required only almost everywhere.
7. **Dimension and constants** (Sections 1 and 6). The primitive of $(1-s^2)^3$ is $s-s^3+3s^5/5-s^7/7$. Evaluation gives the claimed fraction $1-177/(128\sqrt2)$, and the strict integer comparison has margin 2377. The centered projector has squared norm $8/9$. The added Gram matrix has diagonal $10/9$, off-diagonal $1/9$ and least eigenvalue at least one. All new edges are at squared distance two. The finite family follows by strict approximation, without assuming the infimum is attained. The argument specifies no usable witness size.

## Shared cap appendix

The two-step density is the ratio of beta laws with second parameters $m(n-2)/2$ and $m(n-1)/2$. Its singularity at $r=1$ is integrable for $n\ge3$. Truncation gives bounded kernels, and constant row and column tails give convergence in operator norm by Cauchy–Schwarz. Compactness of the one-step operator follows from self-adjointness. The relaxed maximization is weakly compact, and compactness of the operator preserves the bilinear constraint under simultaneous weak limits. Passing to supports uses positivity of the incidence measure.

For right quaternionic lines, traces in the derivative calculation must use **real part**. The real determinant of the exponential on the realification is one since the Hermitian trace vanishes. The off-diagonal block contributes $m(I+(n-2)P_x)/2$ to the sum of basis squares. With $g_x=m(I-nP_x)$ one obtains $g_x^2-mn\,m(I+(n-2)P_x)/2=-m(n-2)g_x/2$. The contraction preserves the semidefinite order by spectral decomposition on the real space of Hermitian matrices.

The two opposite variations preserve perpendicular pairs and preserve null sets by smoothness with smooth inverse on the incidence manifold. In the zero-gradient argument the orbit averages vanish at every scale. Applying this to each Taylor coefficient rules out any first nonzero nonpositive term below order $2j$. The polar factor has the correct ordering for noncommuting matrices since $(e^Ye^Z)^{-*}=e^{-Y}e^{-Z}$. The first and second derivatives after substitution have bounds of orders $2j-1$ and $2j-2$ by analyticity. The contraction gives the **sum** of the two gradients, whereas the first derivative gives their **difference**. Since $n>2$, this would force order at least $2j-2>j-1$ in the original gradient. Finally $h''/h'=-m(n-2)/(2s(1-s)f(s))$ and the negative eigenvalue gives the stated inequality in the correct direction. Tilting by $e^{\epsilon x}$ increases the logarithmic derivative by $\epsilon$. The endpoint singularities of $h'$ cause no problem since its improper integral equals one by continuity of $h$ at both endpoints.

## Local counts and the formal proof

For odd $p$, write $a^2+b^2=-1$ over $\mathbb Z_p$. Use the first three ambient coordinates for the original null plane. In ambient coordinates four through seven, which lie in the complement, use
\[
 x=(a,b,1,0),\qquad y=(-b,a,0,1).
\]
Both are isotropic, they pair to zero, and $e_6,e_7$ are dual to them. For a uniform $z$ modulo $p^j$, translation by the dual vectors shows $(z\cdot x,z\cdot y)\bmod p$ is uniform. Off the fraction $p^{-2}$ with both residues zero, select $x$ if $z\cdot x$ is a unit and $y$ otherwise. Translation by $t$ times the selected vector preserves this case split and changes $Q(z)$ by a unit times $t$. Thus $p^j\Pr(Q(z)=0)\ge 1-p^{-2}$. At two, restricted to the coset above, differences of the corrected polynomial at $w+se_6$ and $w+te_6$ are $(s-t)$ times an odd number. Hence the polynomial is uniform at every finite precision. These are exact finite counts.

Lean bounds the multiplicity of $z\mapsto d z$ by $d^n$ in the full ambient space. At precision $j$ it uses a zero of $Q$ modulo $p^j$ as input for odd $p$, or a zero of the corrected polynomial modulo $2^j$ at two. Thus the lower bound it proves is deliberately weaker than the one in the paper. Let $K$ be the finite set of restricted primes including two. Put $d_p=p^{k_p}$ for odd $p$ and $d_2=4\cdot2^{k_2}$. The resulting constant
\[
 \frac{1}{2\prod_{p\in K}d_p^n}
\]
is strictly positive and independent of the precision. The factor $1/2$ follows by comparing the product of $1-p^{-2}$ with the telescoping product over all integers from 2 to the largest prime involved. This avoids an infinite product theorem.

| Lean source | Scope |
| --- | --- |
| [RealChart](../../verification/FiniteBorsuk/RealChart.lean) | Null-plane splitting, dot product and equal-fiber identity for the chart, reduction modulo a ring homomorphism, surjectivity on the complement |
| [RealPadic](../../verification/FiniteBorsuk/RealPadic.lean) | Hensel lifting for the required square equations, explicit frames in every dimension $n\ge7$, and reduction of the frames |
| [RealLocal](../../verification/FiniteBorsuk/RealLocal.lean) | Odd and dyadic translation counts over finite rings |
| [RealDiagonal](../../verification/FiniteBorsuk/RealDiagonal.lean) | Affine multiplicities, local counts with prescribed divisibility modulo $p^j$ |
| [RealEuler](../../verification/FiniteBorsuk/RealEuler.lean) | Existence of a simultaneous system of planes, elementary product bound and positive lower bound for the finite products |
| [RealResidues](../../verification/FiniteBorsuk/RealResidues.lean) | Averaging over lifts of a finite quotient, measurability of the congruence region, comparison of the product with the restricted probability |
| [RealHaar](../../verification/FiniteBorsuk/RealHaar.lean) | Genuine Haar probability on the compact parameter group, every open neighborhood, the actual prime cutoff $p\le j$, and vanishing at zero via [Transfer.diagonal](../../verification/FiniteBorsuk/Transfer.lean) |
| [RealPairing](../../verification/FiniteBorsuk/RealPairing.lean) | Translation from actual chart-pair congruences to the correlation, and zero incidence on almost every identical slice under the stated analytic hypotheses |
| [RealCorrelation](../../verification/FiniteBorsuk/RealCorrelation.lean) | Construction of the common [Incidence](../../verification/FiniteBorsuk/Incidence.lean) data from the two-parameter integral identity and the slice bound |
| [RealSlices](../../verification/FiniteBorsuk/RealSlices.lean) | Measurability, integrability, positivity and continuity for bounded measurable endpoint evaluations, and the resulting zero-incidence implication |

The system exists for each $n\ge7$. For every such system, Lean constructs Haar probability $db$ on its parameter group $B$ and the finite measures
\[
 \eta_j=\left(\prod_{p\le j} p^j\right)
 db\big|_{\{c:\ 2Q(c_p)=0\bmod p^j\text{ for every prime }p\le j\}}.
\]
The theorem `System.neighborhood_mass` proves eventual positive mass for every open neighborhood of zero. The theorem `System.shift_integral` handles the arithmetic congruences, the shift of variables and the Fubini step.

Take a compact metric space $\Omega$ with a Borel probability $\kappa$ and jointly measurable endpoint evaluations $f,g:B\times \Omega\to [0,1]$. In the intended application, $\Omega$ consists of ordered incident pairs and the two functions evaluate a slice density at their respective endpoints. Lean proves that for $G(b,b')=\int f(b,w)g(b',w)\,d\kappa(w)$, the function $c\mapsto \int G(b,b+c)\,db$ is continuous. The proof identifies it with an inner product in $L^2(db\otimes d\kappa)$ and uses continuity of translation of the second input. The theorem `System.Mark.zero_on_slices` then needs only the convergence to zero of the normalized pair integrals with the actual chart congruences. It yields $G(b,b)=0$ for almost every $b$. The constructor `System.Mark.incidence_data` also fits this result into the abstract two-limit argument with the spectral cutoff identity and slice mass bound as inputs. These declarations and `exists_system` print only propositional extensionality, classical choice and quotient soundness.

## From the integer box to the obstruction

The assumptions of [real_from_formula](../../verification/FiniteBorsuk/RealFormula.lean)
are spelled out in [Boxes](../../verification/FiniteBorsuk/RealEstimates.lean) and its
theorem signature. The proof takes the unmarked limits, a uniform estimate
at those limiting laws and a per-character real inversion formula as
inputs. The first limit permits a constant that depends on the fixed
cylinder.

* [Sampling](../../verification/FiniteBorsuk/Sampling.lean) proves the interval estimate, rational occupancy, Parseval and tensorization for an arbitrary subset of an integer interval. [RealMinor](../../verification/FiniteBorsuk/RealMinor.lean) treats weighted nine-dimensional boxes, including coincident frequencies at the center of an arc. With no orthogonal pair in the support, the complex integral vanishes.
* [RealArcs](../../verification/FiniteBorsuk/RealArcs.lean) gives a disjoint measurable periodic choice of arcs. At a fixed center and scaled displacement bounded by $T$, the choice is forced once $q(T+1)<N$. [RealDissection](../../verification/FiniteBorsuk/RealDissection.lean) proves the product integral formula including the $N^2$ Jacobian.
* [RealCharacters](../../verification/FiniteBorsuk/RealCharacters.lean) constructs a countable union of the finite character groups, exhausts it by increasing finite cutoffs and checks the congruence sum. [RealCenters](../../verification/FiniteBorsuk/RealCenters.lean) and [RealRoots](../../verification/FiniteBorsuk/RealRoots.lean) identify this group with rational centers modulo one and check the phase and denominator. [RealSeries](../../verification/FiniteBorsuk/RealSeries.lean) proves integrability of the inverse-cube bound used at fixed congruence precision.
* [RealWeights](../../verification/FiniteBorsuk/RealWeights.lean) and [SamplePair](../../verification/FiniteBorsuk/SamplePair.lean) relate empirical probability to the box normalization for every sublist. [RealEstimates](../../verification/FiniteBorsuk/RealEstimates.lean) joins these arguments. The finite minor arc bound and vanishing integral are proved for all eligible sublists given individual phase identities, edge detection and list sizes.
* [Selection](../../verification/FiniteBorsuk/Selection.lean) constructs a measurable version of the limiting density with values in $[0,1]$. [RealRadial](../../verification/FiniteBorsuk/RealRadial.lean) compares the support of averages under two radial laws. [DoubleCap](../../verification/FiniteBorsuk/DoubleCap.lean) applies LeanShadow's real spherical theorem, passing from zero incidence to avoidance and evaluating the integral exactly. [RealApplication](../../verification/FiniteBorsuk/RealApplication.lean) assembles the cap and the local argument.

## Specialization to the actual grid

[RealNine](../../verification/FiniteBorsuk/RealNine.lean) goes further than the abstract
box result. It uses a subsequence of radii to avoid a separate lower
density hypothesis. For modulus $M_j=\prod_{p\le j}p^j$, set
$N=16 M_j(r+1)$. The cube $[N/4,5N/16)^9$ lies in the annulus since
$9/16>1/4$ and $225/256<1$. In each coordinate it contains $r+1$
representatives of the chosen residue of the chart at zero modulo
$M_j$. Their product gives at least $(r+1)^9$ admissible vectors.
This lower bound controls the conversion between empirical probability
and normalization by $N^9$. A cofinal sequence in $N$ suffices for the
existence of a finite set.

[RealGrid](../../verification/FiniteBorsuk/RealGrid.lean) proves this lower bound.
[RealLists](../../verification/FiniteBorsuk/RealLists.lean) enumerates the grid without
repeated integer vectors and proves nonvanishing. Proportional vectors
may remain. [RealKernel](../../verification/FiniteBorsuk/RealKernel.lean) proves that
the character phase agrees with every entry of the finite exponential
sum. [RealLaws](../../verification/FiniteBorsuk/RealLaws.lean) constructs the limiting
chart law and adds an independent Haar vector multiplied by $M_j$
to construct the lifts. Projection to the first $j$ levels gives the
same law. [RealLevels](../../verification/FiniteBorsuk/RealLevels.lean) proves that this
implies weak convergence. The endpoint densities use the exact
[radial probabilities](../../verification/FiniteBorsuk/RealRadii.lean) with powers 8 and 7.

The following files address the three analytic inputs to `real_nine`.
[The calculation of constants](real-inputs.md) uses the notation of the
paper. The major estimate below gives a second proof with different
exponents.

* [RealRiemann](../../verification/FiniteBorsuk/RealRiemann.lean) puts together the
  [CRT enumeration](../../verification/FiniteBorsuk/RealCounting.lean), [uniformity of the
  lifted residues](../../verification/FiniteBorsuk/RealFiber.lean), [mesh limit](../../verification/FiniteBorsuk/RealMesh.lean)
  and [polar integration](../../verification/FiniteBorsuk/RealPolar.lean). Applying the
  same limit to the constant test one gives the denominator.
* [RealDual](../../verification/FiniteBorsuk/RealDual.lean) bounds the measure of the
  kernel of a character pairing on the complement by $(4/q)^7$.
  For $r$ the order of the fourth power of the root at one, project
  all $r^9$ coordinate shifts to the complement. The two discarded
  coordinates distinguish the shifts landing in the kernel, so at
  most $r^2$ shifts land there. Translation invariance gives $r^{-7}$
  and $q\le4r$. [RealCancellation](../../verification/FiniteBorsuk/RealCancellation.lean)
  obtains the square root of the kernel bound by Cauchy–Schwarz.
  [RealDecay](../../verification/FiniteBorsuk/RealDecay.lean) applies Plancherel to
  the rescaled shell. [RealMixed](../../verification/FiniteBorsuk/RealMixed.lean)
  combines the estimates and proves integrability.
  [RealMajor](../../verification/FiniteBorsuk/RealMajor.lean) treats all selected laws,
  keeping the two translation offsets fixed for arithmetic cancellation.
* [RealLatitude](../../verification/FiniteBorsuk/RealLatitude.lean) evaluates the density
  of the inner product. [RealRotation](../../verification/FiniteBorsuk/RealRotation.lean)
  proves continuity of the rotation average for measurable selections.
  [RealAngular](../../verification/FiniteBorsuk/RealAngular.lean) then reduces the shell
  integral to a single real Fourier transform. [RealInversion](../../verification/FiniteBorsuk/RealInversion.lean)
  evaluates this transform at zero. The scale cancels $35/32$ and the
  two radial Jacobians. [RealMoment](../../verification/FiniteBorsuk/RealMoment.lean)
  restores the arithmetic character and justifies the exchange of
  integrals by the uniform real bound.

The paper's distinct rational lines and general-order coloring theorems
also need additional arguments beyond the order-nine obstruction.
The quaternionic cap inequality requires a separate proof.

To check the local proof independently run the following from the repository root.

~~~sh
cd verification
lake build FiniteBorsuk.RealSlices
lake env lean --stdin <<'LEAN'
import FiniteBorsuk.RealSlices
open FiniteBorsuk.RealTransfer
#print axioms exists_system
#print axioms System.neighborhood_mass
#print axioms System.Mark.correlation_continuous
#print axioms System.Mark.incidence_data
#print axioms System.Mark.zero_on_slices
#check System.Mark.zero_on_slices
LEAN
~~~
