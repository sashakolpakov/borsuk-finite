import PointCount.Packing
import PointCount.LocalCount
import PointCount.Paper

/-!
Interface to the outstanding analysis in Section 7. The field is a
parameter so that the integral estimates can be supplied over the reals.
No such estimates are postulated as axioms. The implication below
includes truncation, selection of a scale, the numerical local error
estimates, summation over disjoint first supports and finite sampling.
-/

namespace PointCount
open Configuration Selection Records Amplification Lean.Grind Std

attribute [local instance] Sieve.vectorEq

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- Geometric packing of partnered centers at one good scale. The left
and right lists represent the two balls in the given prefix. Each
rectangle requires the local analytic estimates before summing errors. -/
def LocalBlocks (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (C : List Vector9) (M N D R a : Nat) : Prop :=
  ∃ blocks : List (List Vector9 × List Vector9),
    (∀ b ∈ blocks, b.1.Sublist C ∧ b.2.Sublist C) ∧
    blocks.Pairwise (fun b c => ∀ x ∈ b.1, x ∉ c.1) ∧
    R^7 * a^9 ≤ pow10 12 * blocks.length ∧
    ∀ b ∈ blocks, LocalCount.Inputs K M R a N D (rectangle (orth id) b.1 b.2)

/-- The initial and final integrals, one-step truncation, covering and
local estimates that still need analytic proofs. -/
def IntegralEstimates (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (C : List Vector9) (N M J : Nat) : Prop :=
  ∃ (F G e : Nat → K) (cap : K), cap ≤ 1 ∧ 2 * (128 * (1-cap))^2 = 177^2 ∧
    F 0 ≤ Truncation.c 0 * (1 + 35 / 3000) ∧
    1 / 45 - 2 / 10000000 ≤ F 16 ∧
    (∀ i < 16, F (i+1) ≤ F i + (Truncation.c (i+1) - Truncation.c i) * G i + e i) ∧
    (∀ i < 16, e i ≤ Truncation.c (i+1) *
      ((3500 / 3) * Scales.r i + (19 / 10000) * Scales.d i)) ∧
    ∀ i < 16, cap + 2 / 10000000 < G i →
      LocalBlocks K C M N (128*M^2) (J^i) (Scales.invS i)

theorem IntegralEstimates.edges {C : List Vector9} {N M J : Nat} (hc : C.Nodup)
    (hn : pow10 4000000 ≤ N) (lo : 10 ≤ J) (hi : J ≤ pow10 4730) (modulus : M = J^32)
    (data : IntegralEstimates K C N M J) :
    EdgeEstimate N (128*M^2) (orderedPairs (orth id) C) := by
  subst M
  obtain ⟨F,G,e,cap,le,eqn,initial,final,step,err,localBlocks⟩ := data
  apply packed_scale_edge (K := K) hc (Nat.lt_of_lt_of_le (by decide) lo) hi
  refine ⟨F,G,e,cap,le,eqn,initial,final,step,err,?_⟩
  intro i lt good
  obtain ⟨blocks,sub,disjoint,many,inputs⟩ := localBlocks i lt good
  exact ⟨blocks, sub, disjoint, many, fun b hb =>
    LocalCount.count_scale (inputs b hb) lo hi lt hn⟩

namespace Paper
open SieveData

theorem from_integrals
    (data : ∀ C : List Vector9, C.Sublist A → cutoff n ≤ C.length →
      IntegralEstimates K C (pow10 4000000) M J) :
    HeightEdges M (pow10 4000000) u v := by
  intro C sub large
  exact IntegralEstimates.edges (sub.nodup nodup) (Nat.le_refl _)
    (Nat.le_trans (by decide) J_dyadic) J_upper modulus (data C sub large)

theorem count_from_integrals
    (data : ∀ C : List Vector9, C.Sublist A → cutoff n ≤ C.length →
      IntegralEstimates K C (pow10 4000000) M J) :
    CountBounds n (pow10 16000000) samples :=
  count (from_integrals data)

end Paper
end PointCount
