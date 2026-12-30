import LeanShadow.DoubleCap
import LeanShadow.IncidenceDensityRecovery

/-!
# The real rank-one theorem for every order at least three

We use the real shadow inequality and rigidity from LeanShadow. The
change of variable from angular radius to squared axial projection
expresses its sharp profile as 1 − B(1 − B⁻¹(a)). Zero incidence
suffices by passage to Haar density representatives.
-/

noncomputable section
open Set MeasureTheory Real ShadowVerification ShadowVerification.Spherical
open ShadowVerification.CapFunctions ShadowVerification.CapRadius
open scoped RealInnerProductSpace

namespace FiniteBorsuk.RankCap.R

/-- Tail of the squared axial projection, in angular coordinates. -/
def B (m : ℕ) (s : ℝ) := capMass m (arccos (√s))

/-- Inverse on [0,1]. The parameter m is real order minus two. -/
def quantile (m : ℕ) (p : ℝ) := cos (radius m p) ^ 2

def h (m : ℕ) (p : ℝ) := 1 - B m (1 - quantile m p)

private theorem radius_mem' (s : ℝ) : arccos (√s) ∈ Icc 0 (π/2) :=
  ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr (sqrt_nonneg _)⟩

private theorem sq_arccos {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : cos (arccos (√s))^2 = s := by
  rw [cos_arccos (by linarith [sqrt_nonneg s]) (by
    simpa using sqrt_le_sqrt hs.2),sq_sqrt hs.1]

private theorem arccos_sq {r : ℝ} (hr : r ∈ Icc 0 (π/2)) :
    arccos (√(cos r ^ 2)) = r := by
  rw [sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [hr.1,pi_pos],hr.2⟩),
    arccos_cos hr.1 (by linarith [hr.2,pi_pos])]

theorem B_quantile (m : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : B m (quantile m p) = p := by
  rw [B,quantile,arccos_sq (radius_mem m p),mass_radius m p hp]

theorem quantile_B (m : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : quantile m (B m s) = s := by
  rw [quantile,B,radius_mass m _ (radius_mem' s),sq_arccos hs]

theorem h_model (m : ℕ) (p : ℝ) : h m p = CapModel.model m p := by
  have hr := radius_mem m p
  have ht : π/2-radius m p ∈ Icc 0 (π/2) := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  have he : 1 - quantile m p = cos (π/2-radius m p) ^ 2 := by
    rw [quantile,cos_pi_div_two_sub]
    linarith [sin_sq_add_cos_sq (radius m p)]
  rw [h,B,he,arccos_sq ht,CapModel.model,beltMass_complement]

theorem B_half (m : ℕ) : B m (1/2) = DoubleCap.delta m := by
  have hc : cos (π/4)^2 = 1/2 := by
    rw [cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [B,← hc,arccos_sq (Ioo_subset_Icc_self DoubleCap.quarter_pi_mem),DoubleCap.delta]

variable {n : ℕ} [NeZero n]
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Sphere (V n)

def cap (e : S n) (s : ℝ) : Set (S n) := {x | s < ⟪(e:V n),(x:V n)⟫^2}

omit [NeZero n] in
theorem cap_eq (e : S n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    cap e s = SphericalCaps.cap e (arccos (√s)) := by
  ext x
  rw [SphericalMomentBound.cap_threshold e _ (radius_mem' s),sq_arccos hs]
  rfl

variable (μ : Measure (V n)) [μ.IsAddHaarMeasure] (hn : 3 ≤ n)

include hn in
theorem tail (e : S n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    area μ (cap e s) = B (n-2) s := by
  have hd : 1 < Module.finrank ℝ (V n) := by simp only [V,finrank_euclideanSpace_fin]; omega
  rw [cap_eq e hs,SphericalCaps.cap_area μ hd _ _ (radius_mem' s)]
  simp only [B,V,finrank_euclideanSpace_fin]

include hn in
theorem bound (a b : S n) (hab : ⟪(a:V n),(b:V n)⟫ = 0)
    (A D : Set (S n)) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hz : OrthogonalIncidence.measure a b (A ×ˢ D) = 0) :
    h (n-2) (area μ A) + area μ D ≤ 1 := by
  have hd : 2 < Module.finrank ℝ (V n) := by simp only [V,finrank_euclideanSpace_fin]; omega
  have ha : NullMeasurableSet (HaarDensity.representative A) (probability μ) :=
    (HaarDensity.representative_measurable A hA).nullMeasurableSet
  have hd' : NullMeasurableSet (HaarDensity.representative D) (probability μ) :=
    (HaarDensity.representative_measurable D hD).nullMeasurableSet
  have av := IncidenceRecovery.representatives_avoid a b hab A D hA hD hz
  rw [h_model,←HaarDensity.representative_area μ A hA a,
    ←HaarDensity.representative_area μ D hD b]
  have hl := SharpShadow.arbitrary_shadow_inequality μ hd _ ha
  rw [Fintype.card_fin] at hl
  exact (add_le_add_left hl _).trans (DoubleCap.avoiding_inner_budget μ _ _ hd' av)

include hn in
theorem single (a b : S n) (hab : ⟪(a:V n),(b:V n)⟫ = 0)
    (A : Set (S n)) (hA : MeasurableSet A)
    (hz : OrthogonalIncidence.measure a b (A ×ˢ A) = 0) :
    area μ A ≤ B (n-2) (1/2) ∧
      (area μ A = B (n-2) (1/2) → ∃ e : S n, A =ᵐ[probability μ] cap e (1/2)) := by
  have hd : 2 < Module.finrank ℝ (V n) := by simp only [V,finrank_euclideanSpace_fin]; omega
  have ha : NullMeasurableSet (HaarDensity.representative A) (probability μ) :=
    (HaarDensity.representative_measurable A hA).nullMeasurableSet
  have av := IncidenceRecovery.representatives_avoid a b hab A A hA hA hz
  rw [B_half,←HaarDensity.representative_area μ A hA a]
  constructor
  · simpa only [Fintype.card_fin] using DoubleCap.double_cap_bound μ hd _ ha av
  intro he
  obtain ⟨e,eq⟩ := DoubleCap.double_cap_equality μ hd _ ha av (by
    simpa only [Fintype.card_fin] using he)
  refine ⟨e,(HaarDensity.representative_ae μ A hA a).symm.trans ?_⟩
  have hc : cos (π/4)^2 = 1/2 := by
    rw [cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← hc,cap_eq e (by rw [hc]; norm_num),arccos_sq (Ioo_subset_Icc_self DoubleCap.quarter_pi_mem)]
  exact eq

end FiniteBorsuk.RankCap.R
