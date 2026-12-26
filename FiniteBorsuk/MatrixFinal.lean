module

public import FiniteBorsuk.MatrixDirectStage
public import FiniteBorsuk.MatrixKorsky
public import FiniteBorsuk.MatrixPositiveLimit
public import FiniteBorsuk.MatrixWeightedCap

/-!
# The finite Borsuk bound from the matrix singular-value estimate

For each binary form satisfying the spectral estimate, the split
arithmetic grid and the real density calculation supply the finite
stage. No incidence measure or limiting formula is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Signed

variable {u q t : ℕ}

theorem stage_of_spread {hq : 2^u = q+1} {B : BinaryForm u t}
    (hp : 1 ≤ q)
    (hsz : 256 * rows q t ≤ cols q t ∧ 0 < rows q t ∧ 0 < cols q t)
    (hs : Gauss.Spread (generators hq B) (svCount q t))
    (ho : ∀ h ≤ cols q t, Gauss.Orders h (svCount q t * cols q t)
      (svCount q t * cols q t / 16)) :
    Stage q t Gauss.rate := by
  obtain ⟨S⟩ := split_grid_exists hsz.2.1 hsz.1 (show 8 ∣ cols q t from dvd_mul_right _ _)
  let T := presentation hq B hp
  let K := Gauss.realBox (rows q t) (cols q t)
  have hc : IsCompact K := Gauss.realBox_compact _ _
  let : IsProbabilityMeasure (Gauss.uniform K) := by
    refine ⟨?_⟩
    rw [Gauss.uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (realBox_positive hsz.2.1 hsz.1).ne' hc.measure_lt_top.ne]
  have hℓ : 2*T.h < cols q t := by
    have := (application_dimensions T.bound).1
    omega
  obtain ⟨H⟩ := real_control T.M S.A S.R T.positive T.pivots T.scale hℓ S.radius S.region
  apply split_stage T S hsz H
  intro f hf hu hz
  have hr : 0 < svCount q t := Nat.floor_pos.mpr (one_le_pow₀ (svBase_gt hp).le)
  have hm : (q+1)^(2*t) ≤ cols q t := by unfold cols; omega
  refine Gauss.weighted_cap _ K hc (Gauss.realBox_rows _ _)
    (Gauss.realBox_mass _ _ hsz.2.1 hsz.1) hr hs
    (fun h hh => ho h (hh.trans hm)) f hf hu ?_
  intro θ hθ x hx y hy hdx hdy hxy
  apply score_excludes T.M S.A S.R T.positive T.pivots T.scale hℓ S.radius S.region
    f hf hu hz θ hθ x hx.1 y hy.1 hdx hdy
  funext i
  have hmem : realFamily T.M i ∈ Submodule.span ℝ (Set.range (generators hq B)) := by
    rw [← T.span_eq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have h0 := forbidden_iff_span.mp hxy _ hmem
  rw [pairing_eq] at h0
  rw [incidentMap_scale]
  exact (congrArg (fun z => S.R⁻¹ * S.R⁻¹ * z) h0).trans (mul_zero _)

/-- The sole family-level input is the singular-value estimate of
Korsky, Lemma 3.1. All finite, analytic and arithmetic steps are included. -/
theorem asymptotic_of_spread (hq : 2^u = q+1) (hp : 1 ≤ q)
    (hsv : ∀ᶠ t : ℕ in atTop, ∃ B : BinaryForm u t,
      Gauss.Spread (generators hq B) (svCount q t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      NeedsMore d ⌊Real.exp ((d : ℝ) ^ (1 / 2 + δ))⌋₊ := by
  apply asymptotic hp Gauss.rate_pos
  filter_upwards [hsv,Gauss.eventual_orders hp,Gauss.eventual_row_size hp] with t ht ho hsz
  obtain ⟨B,hs⟩ := ht
  exact stage_of_spread hp hsz hs ho

/-- The external estimate with the quantifiers and cutoff in Korsky's
Lemma 3.1, restricted to q + 1 a power of two. -/
def KorskyEstimate : Prop :=
  ∀ᶠ q : ℕ in atTop, ∀ (u : ℕ) (hq : 2^u = q+1), ∀ t : ℕ, q^20 ≤ t →
    ∃ B : BinaryForm u t, topMassBound hq B

/-- Finite Borsuk growth as a consequence of the external estimate alone. -/
theorem asymptotic_of_korsky (h : KorskyEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      NeedsMore d ⌊Real.exp ((d : ℝ) ^ (1 / 2 + δ))⌋₊ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let q := 2^(N+1) - 1
  have hn : N+1 < 2^(N+1) := Nat.lt_two_pow_self
  have hq : 2^(N+1) = q+1 := by unfold q; omega
  apply asymptotic_of_spread hq (by omega)
  filter_upwards [eventually_ge_atTop (q^20)] with t ht
  obtain ⟨B,hB⟩ := hN q (by omega) _ hq t ht
  exact ⟨B,(spread_iff_topMassBound hq B).mpr hB⟩

end FiniteBorsuk.MatrixModel.Pivot.Mesh
