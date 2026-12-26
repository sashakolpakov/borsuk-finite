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

[Reduction.lean](Reduction.lean) proves the real projector distance
formula, the embedding into Euclidean 44-space, the strict numerical
cap comparison, and the deduction of the 46-part lower bound from
an explicit finite approximation hypothesis.
[Quaternionic.lean](Quaternionic.lean) proves the corresponding
52-part deduction for five-dimensional quaternionic vectors, including
the metric and dimension arguments. Its hypothesis asks for a nonempty
finite family of nonzero vectors for every positive $\varepsilon$,
with independence ratio below $5/256+\varepsilon$.
The audit prints both hypotheses and the axioms used. The analytic
transfer and cap proofs are written mathematics. The full theorems
have not been machine checked or peer reviewed.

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
