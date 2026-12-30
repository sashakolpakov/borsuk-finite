# Lean guide for Hexagon 2612.08623, versions 2 and 3

The [version 3 manuscript](../manuscript/finite44.pdf) reports the proofs
of all fifteen numbered results. Their statements and numbering agree with
[version 2](https://hexagonmath.org/pdf/2612.08623v2). The
[verification section of version 2](https://hexagonmath.org/pdf/2612.08623v2#page=20)
describes the earlier state of the formalization. All paths in the table
are relative to the Lake package.

## Checking the results

Run these commands in `verification/` with the toolchain pinned by
`lean-toolchain`.

~~~sh
lake build
lake env lean -DwarningAsError=true TheoremOneAudit.lean
lake env lean -DwarningAsError=true CounterexampleAudit.lean
lake env lean -DwarningAsError=true PaperAudit.lean
lake env lean -DwarningAsError=true PointCountAudit.lean
lake env leanchecker -v PointCount
lake env lean AxiomAudit.lean
~~~

[TheoremOneAudit](TheoremOneAudit.lean) spells out the strict count,
cardinality, ambient metric, rationality, cover obstruction and
bipartite exclusion. [CounterexampleAudit](CounterexampleAudit.lean)
checks the size-free existence results. [PaperAudit](PaperAudit.lean)
checks the metric implication and the weighted theorem.
[PointCountAudit](PointCountAudit.lean) checks the finite counting
library. [AxiomAudit](AxiomAudit.lean) checks project dependencies.
The allowed logical axioms are `propext`, `Classical.choice` and
`Quot.sound`. The [Theorem 1 transcript](../notes/audit/theorem-one-lean.txt)
shows the exact statements and their dependencies. The workflow checks
[exact calculations](exact/)
separately in CI. No proof uses a Python result as an axiom.

## Statement index

| Paper | Lean statements |
| --- | --- |
| Theorem 1 (§1), rational point count | [`Height.theorem_one`, `finite_dim_44_exact`, `Height.selected_metric`](FiniteBorsuk/HeightConclusions.lean) |
| §1, rational lines and height | [Projective identification](FiniteBorsuk/ProjectorVariety.lean), [dense chart](FiniteBorsuk/ProjectorVarietyDensity.lean), [primitive representatives](FiniteBorsuk/ProjectorVarietyHeight.lean), [trace bounds and the auxiliary variable](FiniteBorsuk/ProjectorEquations.lean) |
| §1, tuple equations and rational metric | [`Paper.input_count`, `points_nodup`, `membership`, `lies_in_variety`](PointCount.lean), [`Paper.sample_metric`](FiniteBorsuk/RationalSamples.lean) |
| §1, quotient, trace and example | [`Paper.algebra_count`](PointCount.lean), [`splitting`, `trace_monomial`, `trace_mask`](PointCount/Quotient.lean), [`SixteenLines.example_count`](FiniteBorsuk/SixteenLines.lean), [`Biclique.four_line_test`](FiniteBorsuk/FourLines.lean) |
| §1, diameter graphs and finite selections | [`minimum_cover`, `minimum_partition`, `bFin_greatest`](FiniteBorsuk/FiniteDiameter.lean), [`original_colorable`](FiniteBorsuk/FiniteDiameterOrthants.lean) |
| Theorem 2 (§§1, 6), arbitrary dimension at least 44 | [`finite_dim_44`, `finite_borsuk`](FiniteBorsuk/Finite44.lean), [`FiniteDiameter.lower_bound`](FiniteBorsuk/FiniteDiameterNumbers.lean), [rational variant](FiniteBorsuk/Rational44.lean) |
| Theorem 3 (§2), transfer in all orders at least seven | [`RealSharp.finite_transfer`](FiniteBorsuk/RealSharpTransfer.lean) |
| Lemma 4 (§3), counting identity | [`circle`](FiniteBorsuk/RealSharpCircle.lean), [`Zero.explicit`](FiniteBorsuk/RealSharpLimits.lean) |
| §§3–4, residue cylinders and empirical measures | [`cylinder_limit`, `count_limit`](FiniteBorsuk/RealSharpCylinder.lean), [`subsequence`, `first_limit`](FiniteBorsuk/RealSharpCylinderLimits.lean) |
| Lemma 5 (§4), congruence limit | [`congruence`, `congruence_of_series`](FiniteBorsuk/RealSharpCongruence.lean) |
| Lemma 6 (§5), real incidence | [`real_incidence`](FiniteBorsuk/RealSharpSquare.lean) |
| Lemma 7 (§5), mass near the diagonal | [`neighborhood_mass`, `diagonal`](FiniteBorsuk/RealHaar.lean) |
| §6, mass bound and rational lines | [`mass_bound`](FiniteBorsuk/RealSharpMass.lean), [`integer_family`](FiniteBorsuk/Rational44.lean) |
| §7, sieve specification and coefficient formula | [`prime_product`, `modulus_bits`](FiniteBorsuk/HeightExactPrimes.lean), [`recipe_iff`](FiniteBorsuk/HeightRecipeUnique.lean), [`HeightCoefficient.published`](FiniteBorsuk/HeightCoefficient.lean) |
| Lemma 8 (§7.1), good centers | [`Height.centers`](FiniteBorsuk/HeightInitial.lean) |
| Lemma 9 (§7.2), smoothing and principal integral | [`local_tail`, `local_moment`](FiniteBorsuk/HeightArcSpace.lean), [`two_ball_estimates`](FiniteBorsuk/HeightArcEstimates.lean), [`cube_smoothing`](FiniteBorsuk/HeightArcCubes.lean), [`mainTerm_lower`](FiniteBorsuk/HeightMainTerm.lean) |
| Lemma 10 (§7.3), local pair count | [`group_estimate`](FiniteBorsuk/HeightGroupEstimate.lean), [`local_inputs`, `local_bounds`, `height_edges`](FiniteBorsuk/HeightProof.lean), [`local_count`](FiniteBorsuk/HeightLocalCount.lean) |
| Lemma 11 (§8), components and counting lemma | [`component_iff`, `incidence_variety`](FiniteBorsuk/BicliqueVarietyComponents.lean), [`Biclique.bipcount`](FiniteBorsuk/BicliqueAsymptotic.lean) |
| §9, sampling, normalized size and selection | [`Height.point_count`](FiniteBorsuk/HeightConclusions.lean), [`decimal_count`](FiniteBorsuk/HeightDecimalCount.lean), [`chosen`, `chosen_mem`](FiniteBorsuk/HeightSelector.lean), [`Height.selected_sample`](FiniteBorsuk/HeightConclusions.lean) |
| Theorem 12 (§10), lower bound on the number of weighted lines | [`PointCount.Weighted.Geometry.weighted_bound`](FiniteBorsuk/WeightedLaw.lean) |
| Corollary 13 (§11), fractional and ordinary colorings | [`fractional_transfer`, `ordinary_transfer`](FiniteBorsuk/RealSharpCover.lean), [`ordinary_minima`](FiniteBorsuk/RealSharpRates.lean) |
| Corollary 14 (§11), all three growth rates | [`growth_rates`](FiniteBorsuk/RealSharpRates.lean), [`FiniteDiameter.numbers_eq`](FiniteBorsuk/FiniteDiameterNumbers.lean) |
| Theorem 15 (Appendix), two-family cap inequality and equality case | [Real case](FiniteBorsuk/RankCapReal.lean), [complex and quaternionic pairs](FiniteBorsuk/RankCapPair.lean), [rigidity](FiniteBorsuk/RankCapRigidity.lean), [cap bounds and covering corollary](FiniteBorsuk/RankCap.lean) |

## How to read the formalization

Lean checks mathematical statements. Proofs may use different arguments
and intermediate constants. In particular the dimension statements
use explicit dense rational charts. The quotient is presented by the
congruence generated by the ring laws and the polynomial relations.
The finite sampling proof uses factorial moments. The tip estimate in
the marginal calculation uses a bound of 0.0007 by translation to
half-balls, sufficient for the stated mass of 0.999. The separate
[slice calculation](FiniteBorsuk/HeightTipSlice.lean) proves the printed
0.00012 estimate as well. The comparison of supplementary grids uses
the upper bound needed for the count. A [second calculation](FiniteBorsuk/HeightComparisonSharp.lean)
verifies the printed two-sided estimate.
The [proof notes](../notes/audit/real-v2-lean.md) describe the details.

The selector defines a particular finite list by recursion. The proofs
establish its properties without enumerating that list. Its size
precludes printing the coordinates. The references, historical
comparisons and other authors' results cited for context are outside
the scope of the theorem checks.
