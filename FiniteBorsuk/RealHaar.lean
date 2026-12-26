module

public import FiniteBorsuk.RealResidues
public import FiniteBorsuk.Transfer

/-!
# Positive mass of every neighborhood of zero

This is the real-transfer diagonal lemma on the product of all local
complements. The incident law is the multiple of restricted Haar
probability appearing in Section 4 of the real manuscript.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact

variable {n p : ℕ}

namespace LocalPlane

variable [hp : Fact p.Prime] (A : LocalPlane p n)

theorem compact : CompactSpace A.plane.L := by
  apply isCompact_iff_compactSpace.mp
  have h : IsClosed (A.plane.L : Set (Fin n → ℤ_[p])) := by
    change IsClosed {x | x ⬝ᵥ A.plane.u = 0 ∧ x ⬝ᵥ A.plane.v = 0}
    exact (isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const).inter
      (isClosed_eq (continuous_id.dotProduct continuous_const) continuous_const)
  exact h.isCompact

theorem event_norm {k j : ℕ} (hkj : k ≤ j) (x : A.plane.L)
    (hx : A.event j k (A.plane.mapL (PadicInt.toZModPow j) x)) :
    ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  change ‖x.val‖ ≤ _
  have hp' : 0 < p := hp.out.pos
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨w, hw⟩ := hx.1
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow j) (w.val i)
  have he : PadicInt.toZModPow j (x.val i - (p : ℤ_[p])^k * t) = 0 := by
    rw [map_sub, map_mul, ht, map_pow, map_natCast, sub_eq_zero, ← Nat.cast_pow]
    exact congrFun (congrArg Subtype.val hw) i
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at he
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  have h := dvd_add ((pow_dvd_pow (p : ℤ_[p]) hkj).trans he)
    (dvd_mul_right ((p : ℤ_[p])^k) t)
  rwa [sub_add_cancel] at h

theorem local_basis (U : Set A.plane.L) (hU : U ∈ 𝓝 (0 : A.plane.L)) :
    ∃ k : ℕ, ∀ j : ℕ, k ≤ j → ∀ x : A.plane.L,
      A.event j k (A.plane.mapL (PadicInt.toZModPow j) x) → x ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨k, fun j hkj x hx => hsub ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (A.event_norm hkj x hx).trans_lt hk

end LocalPlane

def primesThrough (j : ℕ) : Finset Nat.Primes :=
  ((Set.finite_Iic j).preimage (f := fun p : Nat.Primes => p.val)
    Nat.Primes.coe_nat_injective.injOn).toFinset

theorem eventually_through (K : Finset Nat.Primes) :
    ∀ᶠ j in atTop, K ⊆ primesThrough j := by
  change ∀ᶠ j in atTop, ∀ p ∈ K, p ∈ primesThrough j
  rw [Finset.eventually_all]
  intro p _
  filter_upwards [eventually_ge_atTop p.val] with j hj
  rw [primesThrough, Set.Finite.mem_toFinset]
  exact hj

namespace System

variable (A : System n)

theorem compact : CompactSpace A.Params := by
  let pinst (p : Nat.Primes) : CompactSpace (A p).plane.L := (A p).compact
  unfold Params
  infer_instance

theorem cylinder {U : Set A.Params} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ (K : Finset Nat.Primes) (k : Nat.Primes → ℕ), binaryPrime ∈ K ∧
      (∀ p, p ∉ K → k p = 0) ∧ ∀ᶠ j in atTop, ∀ x : A.Params,
        A.good (primesThrough j) j k (A.reduction (primesThrough j) j x) → x ∈ U := by
  have hm := hU.mem_nhds h0
  rw [nhds_pi, Filter.mem_pi'] at hm
  obtain ⟨I, T, hT, hsub⟩ := hm
  choose a ha using fun p => (A p).local_basis (T p) (hT p)
  let K := insert binaryPrime I
  let k (p : Nat.Primes) := if p ∈ K then a p else 0
  refine ⟨K, k, Finset.mem_insert_self _ _, fun p hp => by simp [k, hp], ?_⟩
  have hprec : ∀ᶠ j in atTop, ∀ p ∈ K, a p ≤ j :=
    K.eventually_all.mpr (fun p _ => eventually_ge_atTop (a p))
  filter_upwards [eventually_through K, hprec] with j hK hj
  intro x hx
  apply hsub
  intro p hp
  have hp' : p ∈ K := Finset.mem_insert_of_mem hp
  have he := hx ⟨p, hK hp'⟩
  change (A p).event j (k p) ((A p).plane.mapL (PadicInt.toZModPow j) (x p)) at he
  rw [show k p = a p from ite_eq_left hp'] at he
  exact ha p j (hj p hp') (x p) he

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- Haar probability normalized with respect to the whole compact group. -/
def law : Measure A.Params := by
  letI := A.compact
  exact Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance law_probability : IsProbabilityMeasure A.law where
  measure_univ := by
    unfold law
    exact Measure.addHaarMeasure_self

instance law_invariant : A.law.IsAddLeftInvariant := by
  unfold law
  infer_instance

def η (j : ℕ) := A.incidence A.law (primesThrough j) j

instance finite_η (j : ℕ) : IsFiniteMeasure (A.η j) := by
  unfold η
  infer_instance

/-- Every open neighborhood has uniformly positive arithmetic mass at
all sufficiently large precisions, with no assumption on the test function. -/
theorem neighborhood_mass (U : Set A.Params) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ (A.η j).real U := by
  obtain ⟨K, k, h2, hk, he⟩ := A.cylinder hU h0
  obtain ⟨c, hc, hw⟩ := uniform_mass A K h2 k hk
  refine ⟨c, hc, ?_⟩
  filter_upwards [he, eventually_through K, eventually_gt_atTop 0] with j hsub hK hj
  exact (hw j hj _ hK).trans (A.weight_le_mass A.law _ _ k hU hsub)

/-- Lemma on the diagonal, including its conclusion for continuous tests. -/
theorem diagonal {F : A.Params → ℝ} (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hz : Tendsto (fun j => ∫ x, F x ∂A.η j) atTop (𝓝 0)) : F 0 = 0 := by
  let := A.compact
  exact Transfer.diagonal hc hn (fun _ => hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)) A.neighborhood_mass hz

end System
end FiniteBorsuk.RealTransfer
