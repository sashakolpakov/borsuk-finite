# Matrix pairings and finite Borsuk numbers

Reviewed against [matrices.tex](../matrices.tex) and Samuel Korsky’s [Hexagon v1](https://hexagonmath.org/pdf/2612.05775v1), 26 December 2026.

## Finding

**The finite super-square-root bound remains conditional in Lean.** [MatrixSplitModel](../FiniteBorsuk/MatrixSplitModel.lean) derives it from Korsky’s singular-value input and a package of three additional requirements for the split grid. These are uniform domination in rectangular coordinates, local estimates for a real incidence measure, and a real inversion identity for bounded functions on the box. The Gaussian independence estimate from spread, the arithmetic local mass lower bound, the finite character projection and the geometric reduction now have proofs in Lean. The last section below gives the exact quantifiers and normalization.

The finite extension is the most plausible new contribution. A priority claim should be qualified by “to the best of our knowledge.” There is no conclusion here that the finite and unrestricted Borsuk numbers are equal, or that either grows exponentially in the dimension.

## Priority and attribution

* [Korsky, *Beyond the Square Root in Borsuk’s Problem*, pp. 1–6](https://hexagonmath.org/pdf/2612.05775v1#page=2) proves a bound of this shape for compact sets. The PDF is dated 21 December and [the deposit](https://hexagonmath.org/2612.05775v1) is dated 22 December. His pp. 3–5 contain the quadratic embedding, Gaussian method, and matrix family. The arithmetic sampling step in the present draft is separate. Taking a dense finite net need not preserve exact diameter pairs.
* [Akhiiarov, Koshelev, Kupavskii and Raigorodskii, arXiv v3](https://arxiv.org/abs/2610.39460v3) explicitly give finite constructions on the square-root scale, with bases 1.37 and 1.3839 in the all-dimensions and subsequence results, respectively. [Glazyrin, pp. 1–2](https://arxiv.org/pdf/2612.36563#page=1) distinguishes the finite problem from the projective cap bounds. These are useful benchmarks for the claimed improvement.
* [Davies](https://arxiv.org/abs/2610.12301) studies forbidden Euclidean distances, including multiple distances of rational squared lengths. [The euclidean-chromatic-transfer repository](https://github.com/outsidetext/euclidean-chromatic-transfer) is also relevant to the finite approximation methodology. Neither of the statements I located gives the weighted compact-domain matrix theorem. Translation-invariant fixed distances and simultaneous bilinear zeros have different incidence relations. The finite graphs in [the geometric fractional chromatic approach](https://arxiv.org/abs/2605.28709) should also be distinguished from a bound on unrestricted independent subsets in one finite configuration.
* I searched indexed arXiv full text, Hexagon, the open web and GitHub repository metadata and READMEs for combinations of Borsuk, finite sets, compact sets, Korsky, his identifier 2612.05775, bilinear orthogonality, and transfer. I found no earlier public proof of the finite super-square-root conclusion. [One related repository](https://github.com/SatoriYoukai/borsuk-spherical-sets) concerns orthogonality and low-dimensional spherical sets. The search does not establish priority over unindexed, private, differently titled or simultaneous work. In particular the interval after Korsky’s deposit is only four days.

## Checks of the manuscript’s transfer argument

These checks concern the prime-by-prime construction in the paper. The formal application uses the split chart described below.

1. **Full-rank locus and density points.** For fixed full-row-rank Y the map sending H to HYᵀ is onto by a left inverse of Yᵀ. The corresponding argument with X fixed gives both submersions. Compact support allows the same finite atlas to control the marginals. At an incidence point in K² the cutoff is identically one locally. In a radius-t ball the incidence mass is bounded below at order t^(2n−h), while points with either coordinate exceptional account for o(t^n) times O(t^(n−h)). This also treats a loop. Take Borel versions of the limiting densities, clipped to [0,1] and zero outside K. The bounded marginals make the choice immaterial. Lebesgue differentiation and inner regularity then justify the supremum over compact independent subsets.

2. **The prime two.** The displayed u has square −7+3+4=0. The additional vector has square 1+1+4+1−7=0 and product 1+1−2=0 with u, and is orthogonal to the auxiliary w₀. Since u·w₀=r+2 is a unit, v is integral, null and paired to u by 1. Adding 2^(s−1) changes an odd square by 2^s modulo 2^(s+1). This construction gives a Cauchy sequence even though its successive representatives can differ modulo 2^s. In the odd blocks the third-coordinate pairing is 1 and the translated null vector has disjoint support. Orthogonal splitting only requires the hyperbolic plane to be unimodular.

3. **Group and congruences.** Parameterize every middle block as 2Z. The third block becomes T−2ZHZᵀ. All entries are then integral polynomials. At 2 the residue of the frame determines 2Z and T, which suffices for equal fiber masses. It need not determine Z modulo the full modulus. In the original coordinates of the draft the middle block itself is the variable. With D the hyperbolic form, the product of frames depends on the ordered group difference g(g′)⁻¹. Translation invariance works for either marginal, even if the incidence is asymmetric.

4. **Arithmetic decay.** The term χ in §4 is a character evaluated on the pairing. It is a bicharacter on the ambient additive factors. The corrected manuscript now calls it a bilinear phase. Character orthogonality is applied to the target residue group. Conditioning on A and A′ allows the C terms to be absorbed separately before averaging in Z. Independence of A and Z follows from the chart and independent uniform lifts in the local basis. With uniform Z the normalized squared norm is the reciprocal of the cardinality of the image of the linear map. One unit numerator coordinate at each prime power supplies a pivot D times a unit. This gives at least q/gcd(q,D) images per column by the Chinese remainder theorem. The change to a density bounded by 2^(kb) costs at most that factor for the operator norm. Crucially the bound has no dependence on the precision j.

5. **Mass near the diagonal.** For a fixed modulus, congruence of the two chart points and vanishing of their pairing both depend on the group difference. The unrestricted local factors differ from 1 by a summable majorant because b/2>h+1. The tail product is positive by the log bound for factors within 1/2 of 1. At each remaining prime the scaled extra null frame V gives a zero in any prescribed neighborhood. A left inverse of HVᵀ permits arbitrary first-order matrices before taking symmetric and skew parts over the local field. After fixing a nonsingular minor, the rescaled remainder has coefficients in pℤₚ. The resulting perturbation of the identity preserves distances, hence permutes each finite quotient. The small box costs a fixed positive factor depending on the prime and neighborhood. Uniformity in the depth of the neighborhood is unnecessary.

6. **Uniform lattice estimate.** The smooth majorant must be inserted before bounding the norm, as in §5. In the quadratic form of the Gram matrix this increases each coefficient of a squared modulus. The perturbation of the rational phase for |d|≤2RN is at most 2R/q. The large centered residue classes cost O_R(q/N²) in the row bound, since each has O_R(N/q) terms. The remaining classes have boundedly many candidate nearest integers and spacing q|γ|/N after scaling. For γ=0 one uses the cardinality bound alone. Taking the square root and tensoring over columns yields the exponent ℓ/2. The dyadic series converges exactly under the stated strict inequality ℓ/2>2h. Centers are pulled back by multiplication by D, including all of its inverse branches.

7. **Limit order.** For fixed j the lattice weights are bounded and constant on positive support. Their common value cancels from the independence ratio. The weight w is used as a continuous test on K, while the incidence kernel itself counts unweighted forbidden pairs on the selected residues. First let N grow for this fixed j. The bound off the major arcs can deteriorate with j. The second limit uses the summable product of the real and arithmetic operator bounds after pairing with the limiting density. The zero congruence measures are nonnegative. The conditioned laws have fixed marginals, so continuous approximation in L¹ is uniform even when the diagonal neighborhood has tiny mass. The density-point argument applies slice by slice. No exchange of a singular incidence measure with an arbitrary weak limit of densities is required.

## Korsky dependence and Gaussian argument

The precise input is [Lemma 3.1 and the calculation immediately following it](https://hexagonmath.org/pdf/2612.05775v1#page=5). Signed permutation conjugation of matrix units gives integral entries and exchanges the two indices under transpose. The image of the identity is 2^t times the identity. There are (q+1)^(2t) indices, hence that same upper bound on the span dimension h. In block (i,j) the rank is |Wᵢ+Wⱼ| since the translations have disjoint supports. Each site contributes two choices on q equal ordered symbol pairs and four on q(q−1) unequal pairs. This gives (4q²−2q)^t. The signs do not affect this argument. The hard uniform singular-value estimate depends on Korsky’s §§4–9. I checked how it enters and reviewed those sections for conflicts with the parameter choices. This review gives no independent proof or formal certification of that estimate.

[Korsky’s Lemma 2.1](https://hexagonmath.org/pdf/2612.05775v1#page=3) uses ℓ=k⁴. The draft redoes the estimate with ℓ=8(q+1)^(2t), using an operator-norm neighborhood in place of the Frobenius neighborhood. Both changes matter. For the net argument the upper and lower Chernoff exponents per column at ±1/20 are −1/16−log(0.9)/2 and 3/80−log(1.1)/2, both less than −1/200. Thus 2·9^k·exp(−ℓ/200) tends to zero. The two boundary determinants are nonzero polynomials, as evaluation at zero shows.

For the fourth-power bound the difference of independent Gaussians has variance 2. Squaring the characteristic function before integrating accounts for the 4 in det(I+4TTᵀ). In the small-tail case the sum of the remaining 4sᵢ² is at least twice the total squared norm of T. With J=⌊rℓ/16⌋, integrability of all polynomial moments through J follows from rℓ/16≥h. The Taylor remainder estimate holds for every positive z. Compact avoidance supplies flatness at zero for each fixed nonempty independent A, with no uniform separation needed. After the polynomial vanishes the resulting upper bound is uniform in A. The covariance bound 2ℓ gives the exponential moment at 1/(8ℓ), and −128+1024/8=0 checks the Hölder exponents. As h log(rℓ)=o(rℓ), fixed factors and the mass loss from restricting to K can be absorbed.

The draft’s smaller column count improves the exponent from the choice ℓ=k⁴, but is optional for an existence theorem. One can retain Korsky’s longer choice and his original Gaussian domain to remove the net estimate, applying the same transfer argument with a smaller positive exponent.

## What Lean proves

The most specific implication is [`Pivot.Mesh.asymptotic_from_split`](../FiniteBorsuk/MatrixSplitModel.lean). Fix $q\ge 1$ with $q+1=2^u$. Write

$$
k=[q(q+1)]^t,\qquad \ell=8(q+1)^{2t},\qquad
r=\left\lfloor(2q)^t e^{-t/(8q)}\right\rfloor,\qquad
d_0=(4q^2-2q)^t.
$$

Under the hypotheses detailed below, Lean proves that some fixed $\delta>0$ works for **every sufficiently large integer $d$**. There exists a finite subset of the unit sphere in $\mathbb R^d$ of diameter $\sqrt 2$ that no family of $\lfloor\exp(d^{1/2+\delta})\rfloor$ sets of strictly smaller diameter covers. [`NeedsMore`](../FiniteBorsuk/Matrix.lean) allows overlapping pieces. The formal result is conditional. The manuscript also treats rational spaces and continuous weights in the general transfer theorem under its stated column inequalities. The Lean implication here specializes to the Gaussian application.

### Verified steps

**Generators and diameter.** For every binary bilinear form, [MatrixSignedSpan](../FiniteBorsuk/MatrixSignedSpan.lean) and [MatrixPresentation](../FiniteBorsuk/MatrixPresentation.lean) construct integral generators whose real span contains the identity. [MatrixSignedKernel](../FiniteBorsuk/MatrixSignedKernel.lean), [MatrixSignedGram](../FiniteBorsuk/MatrixSignedGram.lean), [MatrixSignedRank](../FiniteBorsuk/MatrixSignedRank.lean) and [MatrixWords](../FiniteBorsuk/MatrixWords.lean) prove that the Kronecker sum is positive semidefinite and has exact rank $d_0$. [MatrixDiameter](../FiniteBorsuk/MatrixDiameter.lean) realizes the forbidden pairs as precisely the pairs at distance $\sqrt 2$ in a common spherical image of all nonzero matrices in dimension $d_0\ell^2$. The [finite reduction](../FiniteBorsuk/Matrix.lean) permits repetitions in the sample and coincidences in the image. [MatrixBasis](../FiniteBorsuk/MatrixBasis.lean) and `Signed.presentation_exists` supply an integral pivot presentation of the span with $1\le h\le(q+1)^{2t}$ equations.

**Gaussian independence.** The implication from singular-value spread to the compact independent-set bound is formalized in [`Gauss.gaussian_independent`](../FiniteBorsuk/MatrixIndependent.lean). For $r>0$, the required numerical inequalities `Orders` and the spread condition, every compact independent family satisfying $XX^\top\preceq 2\ell I$ has standard Gaussian mass at most

$$
\exp(-r\ell/1048576).
$$

The proof uses the following results.

* [MatrixCoordinates](../FiniteBorsuk/MatrixCoordinates.lean) constructs orthogonal coordinates and a positive separation for a compact independent set. [MatrixCauchy](../FiniteBorsuk/MatrixCauchy.lean) and [MatrixCauchyNormal](../FiniteBorsuk/MatrixCauchyNormal.lean) apply Cauchy–Schwarz twice. [MatrixQuadratic](../FiniteBorsuk/MatrixQuadratic.lean) supplies the Gaussian determinant identity. [MatrixDetSpectrum](../FiniteBorsuk/MatrixDetSpectrum.lean) identifies the factors with the actual squared singular values. [MatrixDetDecay](../FiniteBorsuk/MatrixDetDecay.lean) and [MatrixDetMoments](../FiniteBorsuk/MatrixDetMoments.lean) give the resulting decay and absolute moment bounds.
* [MatrixHeat](../FiniteBorsuk/MatrixHeat.lean) evaluates the Gaussian Fourier integral. [MatrixDamping](../FiniteBorsuk/MatrixDamping.lean) proves flatness at zero. [MatrixTaylor](../FiniteBorsuk/MatrixTaylor.lean) uses dominated convergence to prove vanishing through the highest available moment and bounds the remainder for all positive parameters. [MatrixHeatMatrix](../FiniteBorsuk/MatrixHeatMatrix.lean), [MatrixHeatPositive](../FiniteBorsuk/MatrixHeatPositive.lean) and [MatrixGauss](../FiniteBorsuk/MatrixGauss.lean) combine the positive and negative exponential moments. [`eventual_orders`](../FiniteBorsuk/MatrixOrders.lean) proves the numerical conditions with $J=\lfloor r\ell/16\rfloor$ for every $h\le\ell$ once $t$ is large.

**Real domain and weighted estimates.** The Lean domain [`realBox`](../FiniteBorsuk/MatrixRealBox.lean) and the manuscript use the interval $\ell I/4\preceq XX^\top\preceq 2\ell I$. [MatrixHeatRows](../FiniteBorsuk/MatrixHeatRows.lean) proves compactness, full row rank for $\ell>0$ and Gaussian mass at least $1/2$ for $k>0$ and $\ell\ge256k$. [MatrixBoundary](../FiniteBorsuk/MatrixBoundary.lean) proves null boundary. [MatrixWeights](../FiniteBorsuk/MatrixWeights.lean) proves the weighted-uniform identity, absolute continuity of the Gaussian law and the eventual size inequalities. [MatrixRescaling](../FiniteBorsuk/MatrixRescaling.lean) checks the normalized change of scale to the unit box.

Given the ambient measure bounds below, [MatrixDensitySlice](../FiniteBorsuk/MatrixDensitySlice.lean) passes from a measurable set of zero pair mass to compact independent subsets using density points. With spread, [`Geometry.weighted`](../FiniteBorsuk/MatrixAnalytic.lean) bounds the weighted proportion of every measurable $F$ with $\kappa(F\times F)=0$ by $2\exp(-r\ell/1048576)$. The factor two accounts for the mass of the box. This derives the measurable-set estimate used on the slices.

**Split arithmetic construction.** The application has $8\mid\ell$. The manuscript and Lean use a second chart that exploits this divisibility. Put $b=\ell/2-k$. [MatrixSplitFrame](../FiniteBorsuk/MatrixSplitFrame.lean) uses four squares and compactness to obtain matrices $H_j$ of size $\ell/2$ compatible modulo $j!$ and satisfying $H_j H_j^\top=-I$. [MatrixSplitChart](../FiniteBorsuk/MatrixSplitChart.lean) uses two $k\times b$ blocks $Z,W$ and an unrestricted $k\times k$ matrix $T$. Writing $D(g)=T-T^\top-4ZW^\top$ for $g=(Z,W,T)$, the encoded frames satisfy

$$
X(g)X(g')^\top=2D(gg'^{-1}).
$$

[MatrixSplitTower](../FiniteBorsuk/MatrixSplitTower.lean) supplies the compact group of compatible residues and its Haar probability $\rho$. [MatrixSplitEncoder](../FiniteBorsuk/MatrixSplitEncoder.lean) and [MatrixEncoder](../FiniteBorsuk/MatrixEncoder.lean) supply the allowed residue sets, their compatibility and the limiting law's finite projections. `split_grid_exists` constructs a grid for $k>0$, $\ell\ge256k$ and $8\mid\ell$.

The **local mass lower bound is proved** for this chart. For $m\mid n$ positive and any additive map $L$ from square matrices modulo $n$ to $(\mathbb Z/n)^h$, [MatrixSplitCount](../FiniteBorsuk/MatrixSplitCount.lean) and [MatrixSplitCountPoint](../FiniteBorsuk/MatrixSplitCountPoint.lean) give a fraction at least $1/(n^h m^{2kb+k^2})$ satisfying $L(2D(g))=0$ and $g=1\bmod m$. Fixing $W$ makes the constraints additive in $(Z,T)$, so the kernel has size at least the group order divided by the target order. This includes even $n$. For a pivot presentation $T_0$, let $L_j$ reduce its $h$ equations modulo $j!$. [MatrixSplitMass](../FiniteBorsuk/MatrixSplitMass.lean) defines

$$
\eta_j=c(j!)^h\,\rho\big|_{\{g:L_j(2D(g_j))=0\}}.
$$

For any $c>0$, if an open neighborhood $U$ contains the kernel of projection to level $i$, then $\eta_j(U)\ge c/(i!)^{2kb+k^2}$ for every $j\ge i$. Such a level exists for every identity neighborhood. The manuscript also gives a local lifting argument for its prime-by-prime chart when the divisibility condition is unavailable.

**Passage to a finite set.** [MatrixMesh](../FiniteBorsuk/MatrixMesh.lean) and [MatrixRiemann](../FiniteBorsuk/MatrixRiemann.lean) prove the grid counts and weak limits. [Sampling](../FiniteBorsuk/Sampling.lean), [MatrixPivot](../FiniteBorsuk/MatrixPivot.lean), [MatrixGrid](../FiniteBorsuk/MatrixGrid.lean), [MatrixDissection](../FiniteBorsuk/MatrixDissection.lean) and [MatrixFrequency](../FiniteBorsuk/MatrixFrequency.lean) prove the lattice estimates, torus decomposition and summability bounds. [MatrixFourier](../FiniteBorsuk/MatrixFourier.lean) bounds the finite character operator by counting the image of its additive map. [MatrixShift](../FiniteBorsuk/MatrixShift.lean), [MatrixTensor](../FiniteBorsuk/MatrixTensor.lean), [MatrixMajor](../FiniteBorsuk/MatrixMajor.lean) and [MatrixLaw](../FiniteBorsuk/MatrixLaw.lean) combine this estimate with Plancherel on one real row under the rectangular hypotheses below.

**Arithmetic projection.** [MatrixSignal](../FiniteBorsuk/MatrixSignal.lean) replaces the selected pair law by a product of two densities. [MatrixCharacters](../FiniteBorsuk/MatrixCharacters.lean) enumerates the rational frequencies whose denominators divide $j!$. [MatrixSplitWave](../FiniteBorsuk/MatrixSplitWave.lean) sums their phases to $(j!)^h$ times the indicator of the congruence event on the difference of the two group parameters. At each fixed real frequency this event is a finite union of disjoint rectangles. [MatrixRectangularInversion](../FiniteBorsuk/MatrixRectangularInversion.lean) averages each density over the appropriate residue fibers. [MatrixProjection](../FiniteBorsuk/MatrixProjection.lean) then derives the full marked identity from the real inversion hypothesis below. Only finite sums cross the real frequency integral.

[Dominated](../FiniteBorsuk/Dominated.lean) gives integrability at the marked limit. [GroupSlices](../FiniteBorsuk/GroupSlices.lean) and [MatrixSlices](../FiniteBorsuk/MatrixSlices.lean) use the local mass estimate and the incidence identity to pass to slices. [`Model.stage`](../FiniteBorsuk/MatrixModel.lean) then produces finite weighted samples with independence ratio at most $2\exp(-r\ell/1048576)+\varepsilon$ for every $\varepsilon>0$. [MatrixGrowth](../FiniteBorsuk/MatrixGrowth.lean) handles floors, a fixed positive exponent increment, and the passage between consecutive dimensions.

## Explicit hypotheses of `asymptotic_from_split`

[MatrixSplitModel](../FiniteBorsuk/MatrixSplitModel.lean) takes **two eventual assumptions** in addition to $2^u=q+1$ and $q\ge1$. Both concern all sufficiently large $t$ for that fixed $q$. Their quantifiers differ.

1. **`hsv`, the Korsky input.** For each such $t$ there must exist a bilinear form $B$ on $(\mathbb F_2^u)^t$ for which every matrix $V$ in the real span of the signed generators satisfies $2\sum_{i\le r}s_i(V)^2\le\|V\|_F^2$, with the singular values in decreasing order. This is [`Gauss.Spread`](../FiniteBorsuk/MatrixIndependent.lean). The manuscript invokes Korsky for sufficiently large $q$ of the indicated form. The Lean implication takes the existence of suitable forms as a hypothesis even at a fixed $q$.
2. **`hg`, the grid identities.** For each such $t$, **every** binary form $B$, **every** pivot presentation $T_0$ of its generators and **every** `SplitGrid` $S$ of these dimensions must admit an `Identities T₀ S` witness. The proof applies this assumption to one chosen form, presentation and grid. The witness has three substantive requirements, detailed below. Its measures and constants may depend on these data.

### `rect` — uniform domination in rectangular coordinates

Choose one measurable $E\subseteq\mathbb R^\ell$ of finite positive volume, its uniform probability $\mu$, and one nonnegative real constant $C_0$. [`Rectangles`](../FiniteBorsuk/MatrixState.lean) uses width $a=\ell-2k=2b$. For **every** grid level $j$, **every** positive modulus $n$ and **every** pair of row indices $r_1,r_2$, it requires the following representation of the unmarked level law $\nu_j=(\texttt{coding}\ S.A).\texttt{level}\ j$.

* There is an auxiliary probability space $(U,\alpha)$ and two measurable maps into the compact state space. Each takes as input an auxiliary variable, a uniform $a\times k$ matrix over $\mathbb Z/n$, and an independent row with law $\mu$. Each pushforward of this product law, multiplied by $C_0$, must dominate $\nu_j$ as a measure. The maps and auxiliary law may vary with $j,n,r_1,r_2$. The constant and row law are common to all these choices.
* On $E$ the left and right real outputs replace row $r_1$ and row $r_2$ respectively in matrices depending only on their auxiliary variables. For every pair of auxiliary values $u,v$, all residue inputs $i,j'$ and every pair of rows in $E$, the residue Gram matrix modulo $n$ must have the [`shifted`](../FiniteBorsuk/MatrixShift.lean) form
  $$
  L_{u,v}(i)+R_{u,v}(j')+
  (2i^\top+P_u)H^\top(2j'+Q_v^\top).
  $$
  Here $H$ is an invertible $a\times a$ matrix modulo $n$, $P_u,Q_v$ are $k\times a$ matrices and the first two terms are arbitrary single-input corrections.

Here is a way to account for even moduli in this representation. In the split coordinates of the manuscript write the two halves as $(A,Y_+)$ and $(B,Y_-)H$, and put $S=A+B$ and $Y=(Y_+,Y_-)$. Before the independent level noise is added, $S=2I$ and $Y=2\Phi(Z,W)$, where $\Phi(Z,W)=(Z+W,Z-W)$. The signs in the pairing give the unit middle matrix $\operatorname{diag}(I_b,-I_b)$.

Draw the original chart parameters and independent noise as auxiliary variables. Draw a fresh uniform matrix $i$ as above. If $i^\top$ belongs to the image of $\Phi$ modulo $n$, choose a lift of one preimage and translate $(Z,W)$ by that lift before recomputing the full chart, with the same $T$ and noise. For each such $i$ the full output has exactly the original arithmetic law by translation invariance of product Haar measure. The good fraction is at least $2^{-2kb}$ because the image contains all multiples of two. For any other $i$ simply add a lift of $2i^\top$ to $Y$ in the transformed coordinates, leaving the other blocks unchanged. For every $i$ the output has the same $S$ as the auxiliary input, and its $Y$ increases by $2i^\top$ modulo $n$. In the cross term $A(S')^\top+S(A')^\top-S(S')^\top$ only one fresh index occurs in each summand. This gives the two separate correction functions and the required mixed term. The good fraction gives domination even for the full coherent readings.

For the real part one can use the uniform law of the unit cube, exposing the specified row and drawing all other rows independently. Its restriction to the rescaled region, divided by that region's probability, is the real grid law. The product of this reciprocal probability and $2^{2kb}$ is a common domination constant. Turning this construction into a Lean witness is still open.

### `ambient` — the local incidence estimates

Write $K=\texttt{realBox}\ k\ \ell$ and $N=k\ell$. Choose a probability measure $\kappa$ on pairs of real matrices. There must exist a finite measure $\Gamma$ on the same space with $\Gamma|_{K^2}\ll\kappa$ and the following [`DensityBounds`](../FiniteBorsuk/MatrixDensitySlice.lean). At each forbidden pair $(X,Y)\in K^2$ there are an integer $d'\ge0$ and constants $c_1,C_1>0$ such that for all sufficiently small positive $s$, writing $B_X,B_Y$ for the closed balls of radius $s$,

$$
\begin{aligned}
\Gamma(B_X\times B_Y)&\ge c_1s^{N+d'},\\
\Gamma(A\times B_Y)&\le C_1s^{d'}|A| &&(A\subseteq B_X),\\
\Gamma(B_X\times A)&\le C_1s^{d'}|A| &&(A\subseteq B_Y).
\end{aligned}
$$

The upper bounds apply to every measurable $A$ as indicated. The parameters may depend on the pair. The submersion argument in the manuscript suggests $d'=N-h$. Lean proves the density-point deduction from these estimates. Constructing such measures compatibly with the next identity is still required.

### `inversion` and the real pairing

Choose a fixed $c>0$ for the arithmetic measures $\eta_j$ above and use **the same $\kappa$** as in `ambient`. Write $\sigma$ for uniform probability on $K$, $R$ for the grid radius and $F$ for the vector of the $h$ pivot equations on $XY^\top$. For all measurable $f,g$ on the real matrix space taking values in $[0,1]$, put

$$
H_{f,g}(\beta)=\int f(X)g(Y)\cos(2\pi\beta\cdot F(X/R,Y/R))\,d\sigma(X)d\sigma(Y).
$$

The [real inversion hypothesis](../FiniteBorsuk/MatrixRealInversion.lean) requires $H_{f,g}$ to be absolutely integrable on $\mathbb R^h$ and

$$
\int_{\mathbb R^h} H_{f,g}(\beta)\,d\beta
=c\int f(X)g(Y)\,d\kappa(X,Y).
$$

The reduction from the two-mark law to this real statement is proved for every factorial level and every integrable marked transform with the prescribed marginal.

### Proposed normalization for the remaining identity

For the manuscript's incidence measure take $m=\Gamma(K^2)$ and $\kappa=\Gamma|_{K^2}/m$. For $\ell\ge2k$ two disjoint coordinate frames scaled by $\sqrt\ell$ give a regular incidence point in the interior of $K^2$. The local lower bound gives $m>0$. The unscaled inversion factor for two uniform inputs is $m/|K|^2$. The grid evaluates the real pairing at $X/R,Y/R$, dividing it by $R^2$. Changing the $h$ frequency variables therefore suggests $c=R^{2h}m/|K|^2$. The Gaussian weight appears only in the one-point size integrals. This calculation explains the intended choice of constants and leaves the existence of the `Identities` witness open.
