# Matrix pairings and finite Borsuk numbers

Reviewed against [matrices.tex](../../manuscript/matrices.tex) and Samuel Korsky’s [Hexagon v1](https://hexagonmath.org/pdf/2612.05775v1), 26 December 2026.

## Finding

**The remaining mathematical hypothesis in Lean is Korsky’s singular-value estimate.** [MatrixFinal](../../verification/FiniteBorsuk/MatrixFinal.lean) reduces the finite super-square-root bound to the existence of binary bilinear forms with this property. [Korsky’s Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5) supplies them for sufficiently large parameters. Its proof is external to this repository. The split grid, the passage to finite sets and the Gaussian estimate using this input are formalized here. The proof compares volumes of thin neighborhoods of the real equations, avoiding the need to construct a measure on the incidence manifold.

The finite extension is the most plausible new contribution. Priority is uncertain given how recently Korsky’s result appeared. There is no conclusion here that the finite and unrestricted Borsuk numbers are equal, or that either grows exponentially in the dimension.

## Priority and attribution

* [Korsky, *Beyond the Square Root in Borsuk’s Problem*, pp. 1–6](https://hexagonmath.org/pdf/2612.05775v1#page=2) proves a bound of this shape for compact sets. The PDF is dated 21 December and [the deposit](https://hexagonmath.org/2612.05775v1) is dated 22 December. His pp. 3–5 contain the quadratic embedding, Gaussian method, and matrix family. The arithmetic sampling step in the present draft is separate. Taking a dense finite net need not preserve exact diameter pairs.
* [Akhiiarov, Koshelev, Kupavskii and Raigorodskii, arXiv v3](https://arxiv.org/abs/2610.39460v3) explicitly give finite constructions on the square-root scale, with bases 1.37 and 1.3839 in the all-dimensions and subsequence results, respectively. [Glazyrin, pp. 1–2](https://arxiv.org/pdf/2612.36563#page=1) distinguishes the finite problem from the projective cap bounds. These are useful benchmarks for the claimed improvement.
* [Davies](https://arxiv.org/abs/2610.12301) studies forbidden Euclidean distances, including multiple distances of rational squared lengths. [The euclidean-chromatic-transfer repository](https://github.com/outsidetext/euclidean-chromatic-transfer) is also relevant to the finite approximation methodology. Neither of the statements I located gives the weighted compact-domain matrix theorem. Translation-invariant fixed distances and simultaneous bilinear zeros have different incidence relations. The finite graphs in [the geometric fractional chromatic approach](https://arxiv.org/abs/2605.28709) should also be distinguished from a bound on unrestricted independent subsets in one finite configuration.
* I searched indexed arXiv full text, Hexagon, the open web and GitHub repository metadata and READMEs for combinations of Borsuk, finite sets, compact sets, Korsky, his identifier 2612.05775, bilinear orthogonality, and transfer. I found no earlier public proof of the finite super-square-root conclusion. [One related repository](https://github.com/SatoriYoukai/borsuk-spherical-sets) concerns orthogonality and low-dimensional spherical sets. The search does not establish priority over unindexed, private, differently titled or simultaneous work. In particular the interval after Korsky’s deposit is only four days.

## Checks of the manuscript’s transfer argument

These checks concern the prime-by-prime construction in the paper. The formal application uses the split chart described below.

1. **Full-rank locus and density points.** For fixed full-row-rank Y the map sending H to HYᵀ is onto by a left inverse of Yᵀ. The corresponding argument with X fixed gives both submersions. Compact support allows the same finite atlas to control the marginals. At an incidence point in K² the cutoff is identically one locally. In a radius-t ball the incidence mass is bounded below at order t^(2n−h), while points with either coordinate exceptional account for o(t^n) times O(t^(n−h)). This also treats a loop. Take Borel versions of the limiting densities, clipped to [0,1] and zero outside K. The bounded marginals make the choice immaterial. Lebesgue differentiation and inner regularity then justify the supremum over compact independent subsets.

2. **The prime two.** The displayed u has square −7+3+4=0. The additional vector has square 1+1+4+1−7=0 and product 1+1−2=0 with u, and is orthogonal to the auxiliary w₀. Since u·w₀=r+2 is a unit, v is integral, null and paired to u by 1. For $s\ge3$, adding $2^{s-1}$ changes an odd square by 2^s modulo 2^(s+1). This construction gives a Cauchy sequence even though its successive representatives can differ modulo 2^s. In the odd blocks the third-coordinate pairing is 1 and the translated null vector has disjoint support. Orthogonal splitting only requires the hyperbolic plane to be unimodular.

3. **Group and congruences.** Parameterize every middle block as 2Z. The third block becomes T−2ZHZᵀ. All entries are then integral polynomials. At 2 the residue of the frame determines 2Z and T, which suffices for equal fiber masses. It need not determine Z modulo the full modulus. In the original coordinates of the draft the middle block itself is the variable. With D the hyperbolic form, the product of frames depends on the ordered group difference g(g′)⁻¹. Translation invariance works for either marginal, even if the incidence is asymmetric.

4. **Arithmetic decay.** The term χ in §4 is a character evaluated on the pairing. It is a bicharacter on the ambient additive factors. The manuscript calls it a bilinear phase. Character orthogonality is applied to the target residue group. Conditioning on A and A′ allows the C terms to be absorbed separately before averaging in Z. Independence of A and Z follows from the chart and independent uniform lifts in the local basis. With uniform Z the normalized squared norm is the reciprocal of the cardinality of the image of the linear map. One unit numerator coordinate at each prime power supplies a pivot D times a unit. This gives at least q/gcd(q,D) images per column by the Chinese remainder theorem. The change to a density bounded by 2^(kb) costs at most that factor for the operator norm. Crucially the bound has no dependence on the precision j.

5. **Mass near the diagonal.** For a fixed modulus, congruence of the two chart points and vanishing of their pairing both depend on the group difference. The unrestricted local factors differ from 1 by a summable majorant because b/2>h+1. The tail product is positive by the log bound for factors within 1/2 of 1. At each remaining prime the scaled extra null frame V gives a zero in any prescribed neighborhood. A left inverse of HVᵀ permits arbitrary first-order matrices before taking symmetric and skew parts over the local field. After fixing a nonsingular minor, the rescaled remainder has coefficients in pℤₚ. The resulting perturbation of the identity preserves distances, hence permutes each finite quotient. The small box costs a fixed positive factor depending on the prime and neighborhood. Uniformity in the depth of the neighborhood is unnecessary.

6. **Uniform lattice estimate.** The smooth majorant must be inserted before bounding the norm, as in §5. In the quadratic form of the Gram matrix this increases each coefficient of a squared modulus. The perturbation of the rational phase for |d|≤2RN is at most 2R/q. The large centered residue classes cost O_R(q/N²) in the row bound, since each has O_R(N/q) terms. The remaining classes have boundedly many candidate nearest integers and spacing q|γ|/N after scaling. For γ=0 one uses the cardinality bound alone. Taking the square root and tensoring over columns yields the exponent ℓ/2. The dyadic series converges exactly under the stated strict inequality ℓ/2>2h. Centers are pulled back by multiplication by D, including all of its inverse branches.

7. **Limit order.** For fixed j the lattice weights are bounded and constant on positive support. Their common value cancels from the independence ratio. The weight w is used as a continuous test on K, while the incidence kernel itself counts unweighted forbidden pairs on the selected residues. First let N grow for this fixed j. The bound off the major arcs can deteriorate with j. The second limit uses the summable product of the real and arithmetic operator bounds after pairing with the limiting density. The zero congruence measures are nonnegative. The conditioned laws have fixed marginals, so continuous approximation in L¹ is uniform even when the diagonal neighborhood has tiny mass. The density-point argument applies slice by slice. No exchange of a singular incidence measure with an arbitrary weak limit of densities is required.

## Where Korsky’s result enters

Fix $q\ge 1$ and $u$ with $2^u=q+1$. For each $t$ write

$$
k=[q(q+1)]^t,\qquad \ell=8(q+1)^{2t},\qquad
r=\left\lfloor(2q)^t e^{-t/(8q)}\right\rfloor,\qquad
d_0=(4q^2-2q)^t.
$$

The spectral hypothesis `hsv` in [`Pivot.Mesh.asymptotic_of_spread`](../../verification/FiniteBorsuk/MatrixFinal.lean) requires that for every sufficiently large $t$ there exists a form $B$ satisfying
$\texttt{Gauss.Spread}\,(\texttt{generators}\ \texttt{hq}\ B)\,(\texttt{svCount}\ q\ t)$,
where `hq` is the equality $2^u=q+1$. The form may depend on $t$. The definitions match [Korsky’s construction and Lemma 3.1, p. 5](https://hexagonmath.org/pdf/2612.05775v1#page=5) in each of the following respects.

* [`BinaryForm u t`](../../verification/FiniteBorsuk/MatrixPresentation.lean) is a map $B:G\times G\to\mathbb F_2$ additive in each argument, equivalently bilinear over $\mathbb F_2$, for $G=(\mathbb F_2^u)^t$. In [MatrixWords](../../verification/FiniteBorsuk/MatrixWords.lean), a block index $i$ is a word with all symbols nonzero and `words i` is $W_i=\prod_j\{0,i_j\}$.
* Set $U_ve_a=(-1)^{B(v,a)}e_{v+a}$. [`signOf`](../../verification/FiniteBorsuk/MatrixSignedSpan.lean) gives the sign and [`atom`](../../verification/FiniteBorsuk/MatrixSigned.lean) is the coefficient of $e_x$ in $U_ve_a$. Thus the generator indexed by $(a,b)$ has block $i$ equal to $\sum_{v\in W_i}U_v E_{ab}U_v^\top$ and zero off the diagonal blocks. These are the images of the matrix units under Korsky’s $L$. They span its real image. `generatorIndex` enumerates the units and `rowIndex` permutes both matrix axes together, preserving the singular values and Frobenius norm.
* [`Gauss.Spread`](../../verification/FiniteBorsuk/MatrixIndependent.lean) requires $2\sum_{i=1}^r s_i(T)^2\le\sum_{a,b} T_{ab}^2$ throughout that span. [`svSq`](../../verification/FiniteBorsuk/MatrixDetSpectrum.lean) uses the squared singular values in decreasing order with indices starting at zero, so the filter `i.val < r` selects the same terms as [equation (1), p. 3](https://hexagonmath.org/pdf/2612.05775v1#page=3).
* With Korsky’s $N=q^t$, $s=2^t$ and $\alpha=t/q$, his $\lfloor Ns e^{-\alpha/8}\rfloor$ equals $r$ above by [`svCount_eq`](../../verification/FiniteBorsuk/MatrixGrowth.lean). [Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5) applies for all sufficiently large $q$ of the given form and every integer $t\ge q^{20}$. Choosing one such $q$ gives exactly the eventual existence needed here. The column count $\ell$ does not enter that lemma.

The more direct theorem [`asymptotic_of_korsky`](../../verification/FiniteBorsuk/MatrixFinal.lean) accepts the single hypothesis `KorskyEstimate` in terms of the original map $L(X)$. [MatrixKorsky](../../verification/FiniteBorsuk/MatrixKorsky.lean) expands the signed conjugates and proves `span_eq_range` and `spread_iff_topMassBound`. This verifies the passage from the inequality for all $X$ to `Gauss.Spread`, including the cutoff. The [axiom report](lean.txt) prints both `KorskyEstimate` and `topMassBound`. The proof of the estimate in Korsky’s Sections 4–9 remains outside the formal verification.

### Checks of the Gaussian argument

[Korsky’s Lemma 2.1](https://hexagonmath.org/pdf/2612.05775v1#page=3) uses $\ell=k^4$. The manuscript proves its Gaussian estimate for the shorter column count above. A $1/8$-net has size at most $17^k$. The upper and lower Chernoff exponents per column at parameters $1/4$ and $-1/2$ are $-3/8+\log(2)/2$ and $1/4-\log(2)/2$, respectively. Both are below $-1/40$, giving total failure probability at most $2\cdot17^k e^{-\ell/40}\le 1/2$ for $k\ge1$ and $\ell\ge256k$. The two boundary determinants are nonzero at zero.

In the fourth-power bound, the difference of independent Gaussian vectors has covariance $2I$. Squaring the characteristic function before integrating gives the factor $4$ in $\det(I+4TT^\top)$. In the small-tail case, spread gives $\sum_{i>r}4s_i(T)^2\ge2\|T\|_F^2$. The inequality $r\ell/16\ge h$ ensures integrability through moment $J=\lfloor r\ell/16\rfloor$. Compact avoidance supplies the needed decay at zero separately for each nonempty compact independent set. After the polynomial vanishes the Taylor remainder bound holds uniformly in the set.

For the final estimate write $N=r\ell$, $z=J/32$ and $w=r\|P_E(XY^\top)\|_F^2$, where $P_E$ denotes orthogonal projection to the matrix span. On $w\le J^2/16$ one has $w/(4z)\le J/2$. On the complement, $N\le32J$ gives $w/(8N)\ge J/4096$. The two exponential moments bound the squared probability by $e^{-J/2}+2^h e^{-J/4096}$. For $J\ge8192h$ and $J\ge16384$, this is at most $e^{-J/16384}$. Taking square roots and using $J\ge N/32$ gives the stated exponent $-N/1048576$.

## What Lean proves

Under `hq`, `hp : 1 ≤ q` and `hsv` above, [`FiniteBorsuk.MatrixModel.Pivot.Mesh.asymptotic_of_spread`](../../verification/FiniteBorsuk/MatrixFinal.lean) proves that some fixed $\delta>0$ works for **every sufficiently large integer $d$**. There exists a finite subset of the unit sphere in $\mathbb R^d$ of diameter $\sqrt 2$ that no family of $\lfloor\exp(d^{1/2+\delta})\rfloor$ sets of strictly smaller diameter covers. [`NeedsMore`](../../verification/FiniteBorsuk/Matrix.lean) allows overlapping pieces. This implication specializes to the Gaussian application. The paper also treats rational spaces and continuous weights in a general transfer theorem.

The earlier [`asymptotic_from_split`](../../verification/FiniteBorsuk/MatrixSplitModel.lean) takes a further hypothesis `hg` requiring grid identities. The final proof constructs rectangular domination for the split grid and uses a direct Fourier argument in place of the two assumptions about real incidence measures. It therefore drops `hg` entirely.

### Verified steps

**Generators and diameter.** For every binary bilinear form, [MatrixSignedSpan](../../verification/FiniteBorsuk/MatrixSignedSpan.lean) and [MatrixPresentation](../../verification/FiniteBorsuk/MatrixPresentation.lean) construct integral generators whose real span contains the identity. [MatrixSignedKernel](../../verification/FiniteBorsuk/MatrixSignedKernel.lean), [MatrixSignedGram](../../verification/FiniteBorsuk/MatrixSignedGram.lean), [MatrixSignedRank](../../verification/FiniteBorsuk/MatrixSignedRank.lean) and [MatrixWords](../../verification/FiniteBorsuk/MatrixWords.lean) prove that the sum of Kronecker products $\sum_j A_j\otimes A_j$ of the generators is positive semidefinite and has exact rank $d_0$. [MatrixDiameter](../../verification/FiniteBorsuk/MatrixDiameter.lean) realizes the forbidden pairs as precisely the pairs at distance $\sqrt 2$ in a common spherical image of all nonzero matrices in dimension $d_0\ell^2$. The [finite reduction](../../verification/FiniteBorsuk/Matrix.lean) permits repetitions in the sample and coincidences in the image. [MatrixBasis](../../verification/FiniteBorsuk/MatrixBasis.lean) and `Signed.presentation_exists` supply an integral pivot presentation of the span with $1\le h\le(q+1)^{2t}$ equations.

**Gaussian independence.** The implication from singular-value spread to the compact independent-set bound is formalized in [`Gauss.gaussian_independent`](../../verification/FiniteBorsuk/MatrixIndependent.lean). When $r>0$ and the numerical inequalities `Orders` and the spread condition hold, every compact independent family satisfying $XX^\top\preceq 2\ell I$ has standard Gaussian mass at most

$$
\exp(-r\ell/1048576).
$$

The proof uses the following results.

* [MatrixCoordinates](../../verification/FiniteBorsuk/MatrixCoordinates.lean) constructs orthogonal coordinates and a positive separation for a compact independent set. [MatrixCauchy](../../verification/FiniteBorsuk/MatrixCauchy.lean) and [MatrixCauchyNormal](../../verification/FiniteBorsuk/MatrixCauchyNormal.lean) apply Cauchy–Schwarz twice. [MatrixQuadratic](../../verification/FiniteBorsuk/MatrixQuadratic.lean) supplies the Gaussian determinant identity. [MatrixDetSpectrum](../../verification/FiniteBorsuk/MatrixDetSpectrum.lean) identifies the factors with the actual squared singular values. [MatrixDetDecay](../../verification/FiniteBorsuk/MatrixDetDecay.lean) and [MatrixDetMoments](../../verification/FiniteBorsuk/MatrixDetMoments.lean) give the resulting decay and absolute moment bounds.
* [MatrixHeat](../../verification/FiniteBorsuk/MatrixHeat.lean) evaluates the Gaussian Fourier integral. [MatrixDamping](../../verification/FiniteBorsuk/MatrixDamping.lean) proves flatness at zero. [MatrixTaylor](../../verification/FiniteBorsuk/MatrixTaylor.lean) uses dominated convergence to prove vanishing through the highest available moment and bounds the remainder for all positive parameters. [MatrixHeatMatrix](../../verification/FiniteBorsuk/MatrixHeatMatrix.lean), [MatrixHeatPositive](../../verification/FiniteBorsuk/MatrixHeatPositive.lean) and [MatrixGauss](../../verification/FiniteBorsuk/MatrixGauss.lean) combine the positive and negative exponential moments. [`eventual_orders`](../../verification/FiniteBorsuk/MatrixOrders.lean) proves the numerical conditions with $J=\lfloor r\ell/16\rfloor$ for every $h\le\ell$ once $t$ is large.

**Real domain and weighted estimates.** The Lean domain [`realBox`](../../verification/FiniteBorsuk/MatrixRealBox.lean) and the manuscript use the interval $\ell I/4\preceq XX^\top\preceq 2\ell I$. [MatrixHeatRows](../../verification/FiniteBorsuk/MatrixHeatRows.lean) proves compactness, full row rank for $\ell>0$ and Gaussian mass at least $1/2$ for $k>0$ and $\ell\ge256k$. [MatrixBoundary](../../verification/FiniteBorsuk/MatrixBoundary.lean) proves null boundary. [MatrixWeights](../../verification/FiniteBorsuk/MatrixWeights.lean) proves the weighted-uniform identity, absolute continuity of the Gaussian law and the eventual size inequalities. [MatrixRescaling](../../verification/FiniteBorsuk/MatrixRescaling.lean) checks the normalized change of scale to the unit box.

**Split arithmetic construction.** The application has $8\mid\ell$. The manuscript and Lean use a second chart that exploits this divisibility. Put $b=\ell/2-k$. [MatrixSplitFrame](../../verification/FiniteBorsuk/MatrixSplitFrame.lean) uses four squares and compactness to obtain matrices $H_j$ of size $\ell/2$ compatible modulo $j!$ and satisfying $H_j H_j^\top=-I$. [MatrixSplitChart](../../verification/FiniteBorsuk/MatrixSplitChart.lean) uses two $k\times b$ blocks $Z,W$ and an unrestricted $k\times k$ matrix $T$. With $D(g)=T-T^\top-4ZW^\top$ for $g=(Z,W,T)$, the encoded frames satisfy

$$
X(g)X(g')^\top=2D(gg'^{-1}).
$$

[MatrixSplitTower](../../verification/FiniteBorsuk/MatrixSplitTower.lean) supplies the compact group of compatible residues and its Haar probability $\rho$. [MatrixSplitEncoder](../../verification/FiniteBorsuk/MatrixSplitEncoder.lean) and [MatrixEncoder](../../verification/FiniteBorsuk/MatrixEncoder.lean) supply the allowed residue sets, their compatibility and the limiting law's finite projections. `split_grid_exists` constructs a grid for $k>0$, $\ell\ge256k$ and $8\mid\ell$.

The chart gives a local mass lower bound. For $m\mid n$ positive and any additive map $L$ from square matrices modulo $n$ to $(\mathbb Z/n)^h$, [MatrixSplitCount](../../verification/FiniteBorsuk/MatrixSplitCount.lean) and [MatrixSplitCountPoint](../../verification/FiniteBorsuk/MatrixSplitCountPoint.lean) give a fraction at least $1/(n^h m^{2kb+k^2})$ satisfying $L(2D(g))=0$ and $g=1\bmod m$. Fixing $W$ makes the constraints additive in $(Z,T)$, so the kernel has size at least the group order divided by the target order. This includes even $n$. For a pivot presentation $T_0$, let $L_j$ reduce its $h$ equations modulo $j!$. [MatrixSplitMass](../../verification/FiniteBorsuk/MatrixSplitMass.lean) defines

$$
\eta_j=c(j!)^h\,\rho\big|_{\{g:L_j(2D(g_j))=0\}}.
$$

For any $c>0$, if an open neighborhood $U$ contains the kernel of projection to level $i$, then $\eta_j(U)\ge c/(i!)^{2kb+k^2}$ for every $j\ge i$. Such a level exists for every identity neighborhood. The manuscript also gives a local lifting argument for its prime-by-prime chart when the divisibility condition is unavailable.

### Domination for every residue modulus

[`Layout.level_noise`](../../verification/FiniteBorsuk/MatrixNoiseLaw.lean) represents the unmarked level-$j$ distribution on the full state space. The real matrix is uniform on $K/R$, where $K=\texttt{realBox}$ and $R>0$ is the grid radius. Its residue data have the law of

$$
X(g)+j!\,U,
$$

where $g$ is Haar on the split group and $U$ is an independent uniform coherent matrix, both independent of the real matrix. At any finer precision the noise supplies the uniform distribution on all lifts of the level-$j$ reading. [MatrixNoiseDigits](../../verification/FiniteBorsuk/MatrixNoiseDigits.lean) checks this at finite levels. Keeping the entire coherent sequence is important because the selection of a sample point may depend on more than one residue.

For any modulus $n>0$, expose a fresh uniform $2b\times k$ matrix $i$ modulo $n$. Undo the negative orthogonal change of basis on the second half of the columns. Call the two leading $k\times k$ blocks $A,B$, their sum $S$, and the two remaining blocks together $Y$. On the chart $S=2I$ and $Y=2(Z+W,Z-W)$. The [shift construction](../../verification/FiniteBorsuk/MatrixShiftChart.lean) leaves $S$ fixed and changes $Y$ by $2i^\top$ modulo $n$, including in the presence of the noise.

* If $i=2u$, write $u^\top=(u_+,u_-)$. Translate $g$ on the right by a lift of the triple $(u_++u_-,u_+-u_-,0)$ and keep the noise fixed. Each such translation preserves the full law by Haar invariance.
* Otherwise add an integer lift of the change in $Y$ in the original coordinates. The required identity still holds. [MatrixDoubleCount](../../verification/FiniteBorsuk/MatrixDoubleCount.lean) proves that the first case has probability at least $2^{-2kb}$ for every $n$, including even $n$. Hence the resulting law multiplied by $2^{2kb}$ dominates the original one.

The two leading blocks contribute $A(S')^\top+S(A')^\top-S(S')^\top$ to the pairing, a sum of terms that each involve at most one fresh index. [MatrixShiftGram](../../verification/FiniteBorsuk/MatrixShiftGram.lean) gives the remaining product
$(Y+2i^\top)J(Y'+2(i')^\top)^\top$ with $J=\operatorname{diag}(I_b,-I_b)$ invertible modulo every $n$.

[MatrixRowLaw](../../verification/FiniteBorsuk/MatrixRowLaw.lean) and [MatrixRowRefresh](../../verification/FiniteBorsuk/MatrixRowRefresh.lean) expose any chosen real row of the uniform cube independently of the others. Restricting the cube law to $K/R$ costs its reciprocal probability. [`Layout.rectangles`](../../verification/FiniteBorsuk/MatrixShiftRectangle.lean) combines both constructions to prove [`Rectangles`](../../verification/FiniteBorsuk/MatrixState.lean) at width $\ell-2k=2b$. Its domination constant per endpoint is
$2^{2kb}|[-1,1]^{k\ell}|/|K/R|$,
uniform in $j,n$ and the row choices.

### Real pairing through small neighborhoods of zero

Let $\sigma$ be uniform probability on $K$. Let $F_R(X,Y)$ be the [vector of pivot pairings](../../verification/FiniteBorsuk/MatrixIncidenceMap.lean) evaluated on $X/R,Y/R$. For measurable $f,g$ with values in $[0,1]$, [MatrixObserved](../../verification/FiniteBorsuk/MatrixObserved.lean) pushes $f(X)g(Y)\,d\sigma(X)d\sigma(Y)$ forward by $F_R$ to a finite measure $\mu_{f,g}$ on $\mathbb R^h$. Write

$$
K_{f,g}(\beta)=\int e^{2\pi i\beta\cdot z}\,d\mu_{f,g}(z),
\qquad Q(f,g)=\operatorname{Re}\int_{\mathbb R^h} K_{f,g}(\beta)\,d\beta.
$$

[MatrixRowFourier](../../verification/FiniteBorsuk/MatrixRowFourier.lean) bounds $|K_{f,g}(\beta)|$ by a constant times $(1+\|\beta\|)^{-\ell/2}$ uniformly in both marks. The estimate uses a pivot entry and Plancherel on one row at each endpoint. It is integrable for $\ell>2h$.

[`Pivot.fourier_density`](../../verification/FiniteBorsuk/MatrixFourierDensity.lean) proves the density formula for any finite measure with integrable transform. It applies Fourier inversion to continuous test functions convolved with the reflected measure, then approximates indicators of closed balls. For the closed sup-norm ball $B_\varepsilon$ centered at zero, [`scorePair_limit`](../../verification/FiniteBorsuk/MatrixRealLimit.lean) gives

$$
Q(f,g)=\lim_{\varepsilon\downarrow0}
\frac{\mu_{f,g}(B_\varepsilon)}{|B_\varepsilon|}\ge 0.
$$

The radius $R$ stays inside $F_R$ throughout. The arithmetic normalization is $c=1$ in $\eta_j$ above. The Gaussian weight enters the one-point size estimate only.

Suppose $x,y$ are density-one points in $S_\theta=\{X\in K:f(X)\ge\theta\}$ with $\theta>0$ and $F_R(x,y)=0$. Full row rank and the pivots provide [locally uniform bounds on solutions](../../verification/FiniteBorsuk/MatrixSubmersion.lean) of either linear equation with the other endpoint fixed. [MatrixTubeShift](../../verification/FiniteBorsuk/MatrixTubeShift.lean) translates the sections of small neighborhoods of the equation. [MatrixTubePair](../../verification/FiniteBorsuk/MatrixTubePair.lean) and [MatrixTubeGap](../../verification/FiniteBorsuk/MatrixTubeGap.lean) compare a lower bound for the full sections with the loss to the complement of $S_\theta$. [`Tubes.positive`](../../verification/FiniteBorsuk/MatrixTubePositive.lean) deduces that for some $a>0$ and every sufficiently small $\varepsilon>0$,

$$
\big|(S_\theta\times S_\theta)\cap F_R^{-1}(B_\varepsilon)\big|
\ge a |B_\varepsilon|.
$$

The limit then gives $Q(f,f)\ge a\theta^2/|K|^2>0$. Thus [`score_excludes`](../../verification/FiniteBorsuk/MatrixPositiveLimit.lean) rules out forbidden pairs among the density-one points of every positive superlevel set whenever $Q(f,f)=0$. The pivot equations span the required pairings. [`Gauss.weighted_cap`](../../verification/FiniteBorsuk/MatrixWeightedCap.lean) applies the compact independent-set estimate by inner approximation and passes to $\{f>0\}$. This bounds the Gaussian-weighted proportion of $f$ by $2\exp(-r\ell/1048576)$, with the factor two coming from the Gaussian mass of $K$.

### From the frequency bounds to a finite sample

**Lattice estimates.** [MatrixMesh](../../verification/FiniteBorsuk/MatrixMesh.lean) and [MatrixRiemann](../../verification/FiniteBorsuk/MatrixRiemann.lean) prove the grid counts and weak limits. [Sampling](../../verification/FiniteBorsuk/Sampling.lean), [MatrixPivot](../../verification/FiniteBorsuk/MatrixPivot.lean), [MatrixGrid](../../verification/FiniteBorsuk/MatrixGrid.lean), [MatrixDissection](../../verification/FiniteBorsuk/MatrixDissection.lean) and [MatrixFrequency](../../verification/FiniteBorsuk/MatrixFrequency.lean) prove the lattice estimates, torus decomposition and summability bounds. [MatrixFourier](../../verification/FiniteBorsuk/MatrixFourier.lean) bounds the finite character operator by counting the image of its additive map. [MatrixShift](../../verification/FiniteBorsuk/MatrixShift.lean), [MatrixTensor](../../verification/FiniteBorsuk/MatrixTensor.lean), [MatrixMajor](../../verification/FiniteBorsuk/MatrixMajor.lean) and [MatrixLaw](../../verification/FiniteBorsuk/MatrixLaw.lean) combine this estimate with Plancherel on one real row using the proved rectangular domination.

**Projection at each factorial level.** [MatrixSignal](../../verification/FiniteBorsuk/MatrixSignal.lean) represents the limiting selected pair law by a product of two densities. Write $f_g$ for the mark on the real matrix space at group parameter $g$. [MatrixCharacters](../../verification/FiniteBorsuk/MatrixCharacters.lean) enumerates the rational frequencies whose denominators divide $j!$. [MatrixSplitWave](../../verification/FiniteBorsuk/MatrixSplitWave.lean) sums their phases to $(j!)^h$ times the indicator of the congruence event on the ordered group difference. [MatrixProjection](../../verification/FiniteBorsuk/MatrixProjection.lean), [MatrixFrequencyAverage](../../verification/FiniteBorsuk/MatrixFrequencyAverage.lean) and [`direct_formula`](../../verification/FiniteBorsuk/MatrixDirectFormula.lean) identify the integral over those frequencies and all real frequencies with

$$
\int C(v)\,d\eta_j(v),\qquad
C(v)=\int Q(f_{vu},f_u)\,d\rho(u).
$$

[MatrixCorrelation](../../verification/FiniteBorsuk/MatrixCorrelation.lean) proves continuity of $C$ by first taking the Haar correlation at each fixed real frequency, then using the common integrable bound. The real density formula gives $C\ge0$. For an independent marked limit, the full frequency integral vanishes. The cutoffs exhaust the spectrum and [Dominated](../../verification/FiniteBorsuk/Dominated.lean) gives integrability. Hence $\int C\,d\eta_j\to0$. If $C(1)>0$, continuity and the local mass lower bound would give a positive lower bound for these integrals. Consequently $Q(f_u,f_u)=0$ for Haar-almost every $u$.

[MatrixDirect](../../verification/FiniteBorsuk/MatrixDirect.lean) and [`split_stage`](../../verification/FiniteBorsuk/MatrixDirectStage.lean) use the weighted estimate on these slices to obtain finite samples of Gaussian-weighted independence ratio at most $2\exp(-r\ell/1048576)+\varepsilon$ for every $\varepsilon>0$. [MatrixGrowth](../../verification/FiniteBorsuk/MatrixGrowth.lean) handles floors, a fixed positive exponent increment and the passage between consecutive dimensions. [MatrixFinal](../../verification/FiniteBorsuk/MatrixFinal.lean) assembles the implication from `hsv`.
