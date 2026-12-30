import FiniteBorsuk.RankCapCompact
import FiniteBorsuk.RankCapRecovery

/-!
# The rank-one inequality for measured pairs

Inner regularity passes the compact inequality to measurable pairs.
A simultaneous majority test removes a single null set from the
two families to turn zero incidence into pointwise avoidance.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace ENNReal

namespace FiniteBorsuk.RankCap

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [Fact (3 ≤ n)] in
private theorem approx {A : Set S} (hA : MeasurableSet A) {a : ℝ}
    (ha : 0 ≤ a) (ht : a < (σ).real A) :
    ∃ C ⊆ A, IsCompact C ∧ a < (σ).real C := by
  obtain ⟨C,hC,hc,hm⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top σ A)
    ((ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top σ A)).mpr ht)
  exact ⟨C,hC,hc,(ENNReal.ofReal_lt_iff_lt_toReal ha (measure_ne_top σ C)).mp hm⟩

theorem pointwise_bound (A D : Set S) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hi : ∀ x ∈ A, ∀ y ∈ D, H x.val y.val ≠ 0) :
    (β₀).h ((σ).real A) + (σ).real D ≤ 1 := by
  by_contra! hv
  have hpos : 0 < (σ).real A := by
    refine lt_of_le_of_ne measureReal_nonneg ?_
    intro h
    rw [←h,Beta.h_zero,zero_add] at hv
    exact hv.not_ge measureReal_le_one
  have ht : Tendsto (fun x => (β₀).h x + (σ).real D) (𝓝[<] ((σ).real A))
      (𝓝 ((β₀).h ((σ).real A) + (σ).real D)) :=
    ((β₀).continuous_h.continuousAt.tendsto.add_const _).mono_left nhdsWithin_le_nhds
  have hu : ∀ᶠ a in 𝓝[<] ((σ).real A), a ∈ Ioo (0:ℝ) ((σ).real A) := Ioo_mem_nhdsLT hpos
  obtain ⟨a,ha,hv'⟩ := (hu.and (ht.eventually (lt_mem_nhds hv))).exists
  obtain ⟨C,hC,hc,hca⟩ := approx hA ha.1.le ha.2
  have hm : (β₀).h a < (β₀).h ((σ).real C) := (β₀).strictMonoOn_h
    ⟨ha.1.le,ha.2.le.trans measureReal_le_one⟩ ⟨measureReal_nonneg,measureReal_le_one⟩ hca
  obtain ⟨D',hD',hd,hda⟩ := approx hD (sub_nonneg.mpr ((β₀).h_mem a).2)
    (sub_lt_iff_lt_add'.mpr hv')
  have h := compact_cap C D' hc hd (fun x hx y hy => hi _ (hC hx) _ (hD' hy))
  linarith

theorem null_of_avoid (a b : S) (hab : H a.val b.val = 0) (A D : Set S)
    (hi : ∀ x ∈ A, ∀ y ∈ D, H x.val y.val ≠ 0) : incidence a b (A ×ˢ D) = 0 := by
  have hn : ∀ᵐ z ∂incidence a b, z ∉ A ×ˢ D := by
    filter_upwards [support a b hab] with z hz
    exact fun h => hi _ h.1 _ h.2 hz
  simpa only [not_not] using! ae_iff.mp hn

omit [Fact (3 ≤ n)] in
theorem representatives (a b : S) (hab : H a.val b.val = 0) (A D : Set S)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hz : incidence a b (A ×ˢ D) = 0) :
    ∃ N : Set S, MeasurableSet N ∧ (σ) N = 0 ∧
      ∀ x ∈ A, x ∉ N → ∀ y ∈ D, y ∉ N → H x.val y.val ≠ 0 := by
  refine Recovery.representatives σ (rotationsLaw K n) act continuous_act act_one
    act_preserving hA hD (fun x y => H x.val y.val = 0) ?_
  intro x y hxy
  rw [← incidence_eq a b x y hab hxy,incidence,
    Measure.map_apply ((orbit_measurable x).prodMk (orbit_measurable y)) (hA.prod hD)] at hz
  exact hz

/-- Uniform perpendicular pairs. No hypothesis of invariance under
the right action of the unit scalars is required. -/
theorem bound (a b : S) (hab : H a.val b.val = 0) (A D : Set S)
    (hA : MeasurableSet A) (hD : MeasurableSet D) (hz : incidence a b (A ×ˢ D) = 0) :
    (β₀).h ((σ).real A) + (σ).real D ≤ 1 := by
  obtain ⟨N,hN,hn,hi⟩ := representatives a b hab A D hA hD hz
  have h := pointwise_bound (A \ N) (D \ N) (hA.diff hN) (hD.diff hN)
    (fun x hx y hy => hi _ hx.1 hx.2 _ hy.1 hy.2)
  have he : (σ).real N = 0 := by simp [measureReal_def,hn]
  rwa [measureReal_sdiff_null he,measureReal_sdiff_null he] at h

theorem single_bound (a b : S) (hab : H a.val b.val = 0)
    (A : Set S) (hA : MeasurableSet A) (hz : incidence a b (A ×ˢ A) = 0) :
    (σ).real A ≤ (β₀).B (1/2) := by
  have h := bound a b hab A A hA hA hz
  by_contra! he
  have hh := (β₀).strictMonoOn_h ((β₀).B_mem (by norm_num))
    ⟨measureReal_nonneg,measureReal_le_one⟩ he
  rw [Beta.h_half] at hh
  linarith

/-- Arbitrary dual linear maps preserve pointwise avoidance. -/
theorem images_bound {A D : Set S} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hi : ∀ x ∈ A, ∀ y ∈ D, H x.val y.val ≠ 0)
    (T U : E ≃L[ℝ] E) (c : ℝ) (hc : c ≠ 0)
    (ht : ∀ x y : E, H (T x) (U y) = c • H x y) :
    (β₀).h (transformedArea volume A T) + transformedArea volume D U ≤ 1 := by
  refine pointwise_bound _ _ (measurable_action_image T A hA) (measurable_action_image U D hD) ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hx' := (map_ne_zero_iff T T.injective).mpr (unit_ne_zero x)
  have hy' := (map_ne_zero_iff U U.injective).mpr (unit_ne_zero y)
  rw [action_coe,action_coe,hs_left,hs_right,ht]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx'))
    (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hy')) (smul_ne_zero hc (hi _ hx _ hy)))

/-- At equality the unperturbed dual flow has a maximum at zero. -/
theorem critical_self {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0)
    (heq : (σ).real A = (β₀).B (1/2)) (u : S) : Critical A A u u 0 0 := by
  intro e v
  refine Eventually.of_forall fun t => ?_
  have h := images_bound hA hA hi (flowEquiv (column e v) t)
    (flowEquiv (-column e v) t) 1 one_ne_zero (fun x y => by
      rw [flowEquiv_apply, flowEquiv_apply, one_smul]; exact column_dual e v t x y)
  simp only [Beta.H,zero_mul,add_zero,div_one,areaCurve_zero,heq,Beta.h_half,sub_add_cancel]
  exact h

end FiniteBorsuk.RankCap
