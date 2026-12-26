# The finite Borsuk problem

**Status — research drafts and partial formal verification.** The proofs are
under review. A successful Lean build checks the implications listed below.
It does not yet establish any of the three final lower bounds unconditionally.

Drafts dated 26 December 2026. Here $b_{\mathrm{fin}}(d)$
is the largest number of parts of strictly smaller diameter needed
by a finite set in Euclidean dimension $d$.

| Manuscript | Result in the draft | What the proof uses |
| --- | --- | --- |
| [Quaternionic projectors](quaternionic.pdf) · [source](quaternionic.tex) | $b_{\mathrm{fin}}(44+k)\ge52+k$ for every integer $k\ge0$ | Orthogonality of lines in $\mathbb H^5$, the Hurwitz order and a projective cap bound proved in the appendix |
| [Real projectors](finite44.pdf) · [source](finite44.tex) | $b_{\mathrm{fin}}(44+k)\ge46+k$. For $n\ge7$, distinct rational lines in $\mathbb R^n$ attain the measurable independence ratio in the limit | A separate scalar proof, with no quaternionic approximation step |
| [Matrix pairings](matrices.pdf) · [source](matrices.tex) | $\log b_{\mathrm{fin}}(d)\ge d^{1/2+\delta}$ for an absolute $\delta>0$ and all sufficiently large $d$ | The transfer theorem in this draft and the matrix construction in [Korsky, Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5) |

The claims are for **finite Euclidean sets**. Earlier compact examples
can use the closure of every smaller-diameter part. A finite selection
of points from a compact example can lose that obstruction.
[Glazyrin](https://arxiv.org/pdf/2612.36563#page=1) distinguishes the
finite dimension-63 construction from the compact dimension-9 example
and proves an unrestricted bound of 52 in dimension 44. The step that
needs checking here is the transfer to finite sets with exact diameter
edges. None of the drafts determines the first dimension of failure.

## What the literature search found

Read the [three mathematical reviews and priority search](audit/README.md).
The proposed contribution in each case is a transfer to finite families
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
coordinates. The two projective papers include [the same appendix](cap-proof.tex)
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
lake build
lake env lean AxiomAudit.lean
~~~

[check.py](check.py) evaluates both cap fractions exactly and checks
local formulas on deterministic samples at all primes through 31.
These calculations do not establish the limiting arguments.

## What Lean proves

The entry point is [FiniteBorsuk.lean](FiniteBorsuk.lean).
[AxiomAudit.lean](AxiomAudit.lean) prints the signatures of the conditional
results and checks every theorem declaration imported from this project
and the vendored cap library against an allowlist of propositional
extensionality, classical choice and quotient soundness. Hypotheses are
visible in theorem types, so a clean axiom audit does not discharge them.

| Part | Machine checked | Remaining work |
| --- | --- | --- |
| Shared transfer | [Exact torus count](FiniteBorsuk/Torus.lean), [marked samples](FiniteBorsuk/Marked.lean), [two weak limits and dominated convergence](FiniteBorsuk/Transfer.lean), [uniform control of all independent sublists](FiniteBorsuk/Incidence.lean) under the stated estimates | Construct the actual lattice samples, prove equidistribution, bound the frequency integrals through both limits, and identify them with real incidence |
| [Real proof](audit/real.md) | [Local frames](FiniteBorsuk/RealPadic.lean), [positive local mass](FiniteBorsuk/RealHaar.lean), [translation continuity](FiniteBorsuk/RealSlices.lean), [finite character inversion](FiniteBorsuk/RealCharacters.lean), [zero incidence and the real order-nine cap](FiniteBorsuk/DoubleCap.lean), [conditional conclusion](FiniteBorsuk/RealApplication.lean) | Prove the estimates and the inversion formula for the actual real samples. The general rational-line theorem also needs the distinct-line argument. |
| [Quaternionic proof](audit/quaternionic.md) | [Denominators](FiniteBorsuk/Hurwitz.lean), [Dirichlet approximation](FiniteBorsuk/HurwitzApprox.lean), [local frames](FiniteBorsuk/HurwitzFive.lean), [residue density bound](FiniteBorsuk/HurwitzDensity.lean), [cap integral](FiniteBorsuk/CapIntegrals.lean) | Complete the local and analytic estimates and prove the quaternionic projective cap inequality. Evaluating the integral alone does not imply the inequality. |
| Both projector families | [Real embedding](Reduction.lean), [quaternionic embedding](Quaternionic.lean), [extra dimensions and colors](FiniteBorsuk/AugmentGeometry.lean), [conditional conclusions for all k](FiniteBorsuk/AugmentApplications.lean) | Produce finite lists satisfying the analytic hypotheses |
| [Matrix proof](audit/matrices.md) | [Null chart](FiniteBorsuk/MatrixChart.lean), [residue Fourier estimate](FiniteBorsuk/MatrixFourier.lean), [determinant estimate](FiniteBorsuk/MatrixDecay.lean), [weighted transfer](FiniteBorsuk/MatrixTransfer.lean), [metric reduction](FiniteBorsuk/Matrix.lean), [conditional growth for all sufficiently large dimensions](FiniteBorsuk/MatrixGrowth.lean) | Instantiate the analytic transfer and Gaussian bound and supply the matrix family, including the external singular-value theorem |

The real argument uses an adapted [subset of LeanShadow](third_party/LeanShadow/README.md)
under its Apache 2.0 license. This verifies the needed real cap theorem by
a different proof from the shared appendix. No such library is assumed for
the other two arguments.

To rebuild the PDFs, keep the shared appendix alongside both sources.

~~~sh
for paper in finite44 quaternionic matrices
do
  pdflatex -halt-on-error "$paper.tex"
  pdflatex -halt-on-error "$paper.tex"
done
~~~

Alexander Kolpakov directed the investigation. OpenAI Codex assisted
with proof discovery, checking, formalization and drafting.
