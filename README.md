# The finite Borsuk problem

The [revised dimension-44 manuscript](manuscript/finite44.pdf) counts
rational configurations that require at least **46 parts of strictly
smaller diameter**. [Hexagon v2](https://hexagonmath.org/abs/2612.08623v2)
is published. Its [source](https://hexagonmath.org/src/2612.08623v2)
matches the submitted TeX byte for byte. [Page 20](https://hexagonmath.org/pdf/2612.08623v2#page=20)
links back to this repository and the proof revisions available at publication.
See the [audit](notes/audit/real-v2.md) and [publication record](notes/audit/finite44-hexagon-v2.json).

The construction uses the eight-dimensional variety of trace-one
symmetric projectors in nine variables. From a specified family of
rational lines of height at most $10^{4\,000\,000}$, choose an ordered
sample of $m=10^{16\,000\,000}$ distinct lines. More than a fraction
$1-10^{-1000}$ of these samples give the desired obstruction in
$\mathbb Q^{44}$ and have no $K_{10,10}$ in their diameter graph.
The same count equals $m!$ times the dimension of a quotient of a
polynomial ring over $\mathbb Q$. The bound is too large for enumeration.

**Lean status.** [Theorem 1](verification/FiniteBorsuk/HeightConclusions.lean)
proves the strict count for the published sieve and the obstruction
for the full sieve. Its Euclidean conclusion, `finite_dim_44_exact`,
gives exactly $10^{16\,000\,000}$ rational points of diameter $\sqrt 2$
in dimension 44. No 45 sets of smaller diameter cover them, and their
diameter graph contains no $K_{10,10}$. The
[statement and axiom audit](verification/TheoremOneAudit.lean)
checks these parameters directly.

[Theorem 2](verification/FiniteBorsuk/Finite44.lean) extends the obstruction
to every dimension $d\ge44$. A separate
[proof over rational points](verification/FiniteBorsuk/Rational44.lean)
uses asymptotic transfer in dimension 44. The
[weighted lower bound](verification/FiniteBorsuk/WeightedLaw.lean)
in Section 10 applies to independence certificates on arbitrary lines.
See the [statement index for the full paper](verification/Hexagon.md),
the [verification guide](verification/README.md) and
[proof notes](notes/audit/real-v2-lean.md) for the entry points.

## Repository guide

| Directory | Start here |
| --- | --- |
| [manuscript/](manuscript/README.md) | [Current paper](manuscript/finite44.pdf), [TeX entry point](manuscript/finite44.tex), [archived Hexagon v1](manuscript/hexagon-v1/published.pdf) and instructions for building all four papers |
| [notes/](notes/README.md) | [Geometry and proof strategy](notes/overview.md), [bipartite incidence count](notes/bicliques44.pdf), [research below dimension 44](notes/research/README.md) and [historical reviews](notes/audit/README.md) |
| [verification/](verification/README.md) | [Lean project](verification/FiniteBorsuk.lean), [axiom audit](verification/AxiomAudit.lean), [quantitative proofs](verification/PointCount.lean) and [exact arithmetic checks](verification/exact/README.md) |

## Results and verification

Let $b_{\mathrm{fin}}(d)$ be the largest number of parts of strictly
smaller diameter required by a finite set of positive diameter in
$\mathbb R^d$. In the table $k$ is a nonnegative integer.

| Paper | Bound | Scope of the Lean proofs |
| --- | --- | --- |
| [Real projectors](manuscript/finite44.pdf) | $b_{\mathrm{fin}}(44+k)\ge46+k$ | [Existence](verification/FiniteBorsuk/Finite44.lean) and the [geometry of each tuple](verification/PointCount.lean). The [quantitative count](verification/PointCount.lean) assumes the induced edge estimate. |
| [Quaternionic projectors](manuscript/quaternionic.pdf) | $b_{\mathrm{fin}}(44+k)\ge52+k$ | [Unconditional existence](verification/FiniteBorsuk/Finite52.lean), including overlapping covers. This separate proof gives no practical point count. |
| [Complex projectors](manuscript/complex.pdf) | $b_{\mathrm{fin}}(n^2-1+k)\ge 2^{n-1}+1+k$ for $n\ge5$ | No formal proof yet. At $n=7$ this gives 65 parts in dimension 48. |
| [Matrix pairings](manuscript/matrices.pdf) | $\log b_{\mathrm{fin}}(d)\ge d^{1/2+\delta}$ for some $\delta>0$ and all sufficiently large $d$ | The [formal implication](verification/FiniteBorsuk/MatrixFinal.lean) assumes the singular-value estimate in [Korsky’s Lemma 3.1](https://hexagonmath.org/pdf/2612.05775v1#page=5). |

Dimension 44 remains the smallest dimension with a proved finite
counterexample in this repository. Whether the
[57,600-point configuration in dimension 42](notes/research/e8_pair.md)
requires 44 colors is open. The [priority review](notes/audit/README.md)
discusses [Grinsztajn's 321-point example in dimension 63](https://github.com/maaxgrin/borsuk-63-counterexample)
and the distinction between compact and finite examples.

Alexander Kolpakov directed the investigation. OpenAI Codex assisted
with proof discovery, checking, formalization and drafting.
