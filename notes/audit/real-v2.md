# Audit of the second version of the dimension-44 paper

28 December 2026. This is an AI-assisted mathematical and computational
review. The [paper](../../manuscript/finite44.pdf) states the point count
as Theorem 1 and the existence theorem from [Hexagon v1](https://hexagonmath.org/abs/2612.08623v1)
as Theorem 2. The [earlier review](real.md) uses the original numbering.

## Findings

The review found no remaining error in the deductions checked below.
It corrected two internal section references, made the varying sample
size in Section 10 explicit, and clarified three details in Section 7.
Those details concern the antipodes of a spherical slice, the domain
of the reweighted incidence measure and the reduction of the lifted
residues. The quantitative theorem still has inputs outside Lean.

## Configuration and geometry

* For nonzero rational representatives, the denominators $Q(x_i)$
  are positive. The Gram determinant detects equal projective lines.
  In the bipartite test the terms are nonnegative, so the nonvanishing
  sum excludes precisely the forbidden cross incidences. Both ten-element
  sides may have internal edges.
* For a diagonal of trace zero the reflection sends its last eight
  entries to $d_i+d_1/2$ in one-based indexing. The sum and difference
  of a pair of off-diagonal entries contribute twice their squared
  norm. The [cleared distance identity](../../verification/PointCount/Geometry.lean)
  uses the common denominator $6Q(x)Q(y)$.
* At $k=\lceil m/45\rceil$, the independence equations give
  $45(k-1)<m$. The Boolean quotient first splits over all subsets,
  then drops those with wrong size or a forbidden support. Repeating a
  support for different bipartite labels changes neither its zero test
  nor the product of masks. Only orderings of the selected vertices
  supply the factor $m!$.

## Height sieve and local count

1. The two-adic chart has $2^7$ lifts per residue at the parameter
   precision. This gives $\rho=1/(128M^2)$ and $\rho_R=\rho/R^7$.
   The arithmetic check recomputed all 430 prime factors and the
   444,474-bit modulus, with both residue vectors. The sign condition
   and primitivity select at most one representative per rational line.
2. Summing the error estimates in Section 7.1 gives less than
   $5.91\cdot10^{-7}$. With the larger allowance $6.5\cdot10^{-7}$
   the contradiction still has margin greater than $1.83\cdot10^{-7}$.
   Each discarded spherical slice remains perpendicular-pair-free
   upon adjoining antipodes. This permits the projective cap estimate.
3. For the seven transverse variables, the volume estimate is below
   $6s^7$, and $6^{5/7}<4$ controls the first moment of the Fourier
   integral. The two integration-by-parts costs have combined coefficient
   at most $2\cdot2\pi\cdot50\cdot1.01<1000$. On the product of the
   two radius-$s$ balls the marginal losses total less than $0.00036$.
   The principal coefficient after smoothing is at least
   $4.1\cdot10^{-17}$ times the kernel mass.
4. In Section 7.3 the mixed term is $4R^2 z_1\cdot z_2$.
   Since $R\mid M$ and $q\mid\ell$, the reduced denominator
   $q/\gcd(q,4R^2)$ divides $\ell/R$. The arithmetic kernel therefore
   acts on seven free coordinates. The extra coprime residues act on
   nine. The coprime contribution is below $0.82$ of the principal
   term and the remaining cost is below $10^{-19}R^2s^{17}$.
   After the arc errors the normalized lower bound exceeds
   $3.49\cdot10^{-18}R^2s^{17}$, sufficient for the claimed
   $10^{-18}R^2s^{17}$.

## Removing exceptional samples

* For each rank $2\le d\le7$ the sum of inverse tenth powers of
  covolumes is less than $2^{210+7\cdot22}=2^{364}$. The cell-volume
  estimate uses $9^7<2^{23}$. Summing the two ranks gives the coefficient
  $36\cdot2^{1188}<10^{400}$ in the full-ball bound. Its sharper
  constant is compatible with the [companion note](../bicliques44.pdf).
* The record determines its residual set by replay. The record size is
  below $10^{-20}m$. Multiplying the bound for a specified record by
  $\binom nj$ possible records cancels the denominator in
  $\binom mj/\binom nj$. The resulting bound controls the sum of event
  incidences, including overlaps, as required by
  [the Lean count](../../verification/PointCount/Rational.lean).
* A twenty-element support occurs with relative frequency at most
  $(m/n)^{20}$. The exponent of the bipartite loss is bounded by
  $400+360\,000\,000-390\,000\,000<-2000$. Both losses together are
  strictly below $10^{-1000}$.
* The weighted lower bound uses disjoint basis events in eight draws
  and charges each surviving edge to its lower-scoring endpoint.
  At $62\cdot10^{12}$ lines the conservative expectation exceeds
  $1/45$ by more than $10^{-8}$. This lower bound is specific to the
  independence criterion.

## Reproduction at the submitted revision

The [GitHub Actions run](https://github.com/sashakolpakov/borsuk-finite/actions/runs/52390927032)
checked [revision 4a010f1](https://github.com/sashakolpakov/borsuk-finite/tree/4a010f11412a6c008cb9b5518a9cc72be7f47253/verification).
The audit covered 308 PointCount, 4,555 original project and 1,519
LeanShadow theorem declarations. The checker replayed all eleven
PointCount modules. All [five exact checks](../../verification/exact/README.md)
passed. Direct enumeration and the trace calculation agreed on 108 of
8,008 six-element subsets and 77,760 ordered tuples in the toy example.

The [original theorem types](https://github.com/sashakolpakov/borsuk-finite/blob/4a010f11412a6c008cb9b5518a9cc72be7f47253/notes/point-count-lean.txt)
record the hypotheses. At that revision the input size, bound on bipartite
supports, record coverage and mass estimates were assumptions.
The truncation proof took the integral inequalities as inputs.
The quotient isomorphism, weighted lower bound and general transfer
were written arguments at submission. The older existence theorem is unconditional.

The single-file source built with [the export script](../../manuscript/build.py)
and the modular source have identical page renderings and text in the
local two-pass build. All eleven bibliography entries are cited. The
publication source has SHA-256 `e32526245ddba3d3929642fe4fde04857d17a1636512f6c8981d75bb890184fa`.

## Publication and subsequent Lean proofs

[Hexagon v2](https://hexagonmath.org/abs/2612.08623v2) is public. The single
94,580-byte file in the [public archive](https://hexagonmath.org/src/2612.08623v2)
agrees byte for byte with the export of revision `14b524e`. The
[record](finite44-hexagon-v2.json) includes both SHA-256 values. The
[PDF on page 20](https://hexagonmath.org/pdf/2612.08623v2#page=20) links to
the live repository, the existence proof and the original quantitative library.

The [finite counting library](../point-count-lean.txt) isolates the
induced edge estimate as a hypothesis. The subsequent
[proof for the published sieve](../../verification/FiniteBorsuk/HeightProof.lean)
discharges it. See the [unconditional statement and axiom check](theorem-one-lean.txt),
[proof notes](real-v2-lean.md) and [statement index](../../verification/Hexagon.md).
