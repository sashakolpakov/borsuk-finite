import FiniteBorsuk.HeightIncidenceFourier
import FiniteBorsuk.HeightIncidenceProjection
import FiniteBorsuk.HeightArcSpace

/-!
# Exact marginals of real incidence

For a test at the first endpoint, project the second ball along that
endpoint. The density of the resulting scalar product varies continuously
at zero. Its inverse Fourier transform is the real-place oscillatory
integral, so inversion at zero computes the marginal. Interchanging the
two endpoints gives the other marginal.
-/

noncomputable section
open MeasureTheory FourierTransform Set Metric Filter
open scoped RealInnerProductSpace Classical
namespace FiniteBorsuk.Height
namespace Incidence
open HeightArc.Smooth

private def envelope (s : ℝ) := 2 * (omega8 * s^8)

private theorem envelope_nonneg (s : ℝ) : 0 ≤ envelope s := by
  unfold envelope omega8
  positivity

private theorem density_bound (y : Space) (s : ℝ) {z : Space} (hz : z ∈ shell) (u : ℝ) :
    |density y s z u| ≤ envelope s := by
  have hp : ∀ a, 0 ≤ profile a := fun a => by unfold profile; positivity
  have hu (a : ℝ) : profile a ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) (max_le (sub_le_self _ (sq_nonneg _)) zero_le_one)
  have hn : 1/2 ≤ ‖z‖ := hz.1
  have hc : 0 ≤ omega8 * s^8 := by unfold omega8; positivity
  unfold density
  rw [abs_of_nonneg (mul_nonneg (div_nonneg hc (norm_nonneg _)) (hp _))]
  apply (mul_le_of_le_one_right (div_nonneg hc (norm_nonneg _)) (hu _)).trans
  rw [envelope, div_le_iff₀ (by linarith : 0 < ‖z‖)]
  nlinarith only [mul_le_mul_of_nonneg_left hn hc]

private theorem density_bounded_support {y z : Space} {s u : ℝ} (hs : 0 < s)
    (hz : z ∈ shell) (hu : u ∉ Icc (-(‖y‖+s)) (‖y‖+s)) :
    density y s z u = 0 := by
  have h : |⟪y,z⟫| ≤ ‖y‖ := (abs_real_inner_le_norm y z).trans
    (mul_le_of_le_one_right (norm_nonneg _) hz.2)
  have hn : 1/2 ≤ ‖z‖ := hz.1
  have hp : 0 < s * ‖z‖ := mul_pos hs (by linarith)
  have hg : 1 ≤ |(⟪y,z⟫ - u) / (s*‖z‖)| := by
    rw [abs_div,abs_of_pos hp,one_le_div hp]
    by_contra! hh
    have he := abs_lt.mp hh
    have h' := mul_le_of_le_one_right hs.le hz.2
    exact hu ⟨by linarith [(abs_le.mp h).1,he.2],by linarith [(abs_le.mp h).2,he.1]⟩
  have he := (one_le_sq_iff_one_le_abs _).mpr hg
  simp [density,profile,max_eq_right (sub_nonpos.mpr he)]

private theorem density_measurable (y : Space) (s : ℝ) :
    Measurable (Function.uncurry (density y s)) := by
  unfold Function.uncurry density profile
  fun_prop

private theorem density_continuous (y : Space) (s : ℝ) (z : Space) :
    Continuous (density y s z) := by
  unfold density profile
  fun_prop

variable {f g : Space → ℂ}

private def coeff (f : Space → ℂ) (y : Space) (s : ℝ) (z : Space) (u : ℝ) : ℂ :=
  f z * density y s z u

private theorem coeff_bound (hf : Test f) (y : Space) (s : ℝ) (z : Space) (u : ℝ) :
    ‖coeff f y s z u‖ ≤ ‖f z‖ * envelope s := by
  unfold coeff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hz : z ∈ shell
  · exact mul_le_mul_of_nonneg_left (density_bound y s hz u) (norm_nonneg _)
  simp [hf.zero _ hz]

private theorem coeff_measurable (hf : Test f) (y : Space) (s : ℝ) :
    Measurable (Function.uncurry (coeff f y s)) :=
  (hf.measurable.comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp (density_measurable y s))

private theorem coeff_integrable (hf : Test f) (y : Space) {s : ℝ} (hs : 0 < s) :
    Integrable (Function.uncurry (coeff f y s)) (volume.prod volume) := by
  let I := Icc (-(‖y‖+s)) (‖y‖+s)
  have hi : Integrable (I.indicator (fun _ => envelope s)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top)
  refine (hf.integrable.norm.mul_prod hi).mono' (coeff_measurable hf y s).aestronglyMeasurable ?_
  refine Eventually.of_forall fun p => ?_
  by_cases hu : p.2 ∈ I
  · rw [indicator_of_mem hu]
    exact coeff_bound hf y s _ _
  rw [indicator_of_notMem hu]
  by_cases hz : p.1 ∈ shell
  · simp [Function.uncurry,coeff,density_bounded_support (y := y) hs hz hu]
  simp [Function.uncurry,coeff,hf.zero _ hz]

private def scalar (f : Space → ℂ) (y : Space) (s u : ℝ) : ℂ := ∫ z, coeff f y s z u

private theorem scalar_continuous (hf : Test f) (y : Space) (s : ℝ) :
    Continuous (scalar f y s) := by
  unfold scalar
  apply continuous_of_dominated (bound := fun z => ‖f z‖ * envelope s)
  · exact fun u => ((coeff_measurable hf y s).comp
      (measurable_id.prodMk (measurable_const (a := u)))).aestronglyMeasurable
  · exact fun u => Eventually.of_forall fun z => coeff_bound hf y s _ _
  · exact hf.integrable.norm.mul_const _
  · exact Eventually.of_forall fun z => continuous_const.mul
      (Complex.continuous_ofReal.comp (density_continuous y s z))

def cut (y : Space) (s : ℝ) (g : Space → ℂ) := (ball y s).indicator g

theorem cut_test {y : Space} {s : ℝ} (hy : ball y s ⊆ shell)
    (hg : Measurable g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) : Test (cut y s g) := by
  refine ⟨hg.indicator measurableSet_ball, ⟨C,?_⟩,?_⟩
  · intro z
    by_cases h : z ∈ ball y s
    · simpa [cut,h] using hC z
    simp only [cut,indicator_of_notMem h,norm_zero]
    exact (norm_nonneg _).trans (hC z)
  exact fun z hz => indicator_of_notMem (fun h => hz (hy h)) _

theorem one_test {y : Space} {s : ℝ} (hy : ball y s ⊆ shell) :
    Test (cut y s 1) :=
  cut_test hy measurable_const (C := 1) (fun _ => by simp)

private theorem wave_ball (hf : Test f) {y : Space} {s : ℝ}
    (hs : 0 < s) (hy : ball y s ⊆ shell) :
    wave f (cut y s 1) = 𝓕⁻ (scalar f y s) := by
  ext1 t
  let K (z : Space) (u : ℝ) := osc (t*u) * coeff f y s z u
  have hi : Integrable (Function.uncurry K) (volume.prod volume) := by
    apply (coeff_integrable hf y hs).mono
    · exact ((show Continuous (fun p : Space × ℝ => osc (t*p.2)) by unfold osc; fun_prop).measurable.mul
        (coeff_measurable hf y s)).aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      simp [K,Function.uncurry,norm_mul,osc_unit]
  rw [wave]
  refine (integral_prod _ (amplitude hf (one_test hy) t)).trans ?_
  trans ∫ z, ∫ u, K z u
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    trans f z * ∫ w in ball y s, osc (t*⟪z,w⟫)
    · rw [← integral_indicator measurableSet_ball, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases h : w ∈ ball y s <;> simp [cut,h,mul_comm]
    · by_cases hz : z ∈ shell
      · have hn : 1/2 ≤ ‖z‖ := hz.1
        rw [projection z y hs (by linarith) t, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun u => by unfold K coeff; ring)
      simp [K,coeff,hf.zero _ hz]
  rw [integral_integral_swap hi,Real.fourierInv_eq]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hosc : osc (t*u) = (Real.fourierChar ⟪u,t⟫ : ℂ) := by
    unfold osc
    rw [Real.fourierChar_apply,Real.inner_apply]
    push_cast
    ring_nf
  simp only [K,scalar,integral_const_mul,Circle.smul_def,smul_eq_mul,hosc]

private theorem wave_comm (hf : Test f) (hg : Test g) : wave f g = wave g f := by
  ext1 t
  refine (integral_prod_symm _ (amplitude hf hg t)).trans ?_
  refine Eq.trans ?_ (integral_prod _ (amplitude hg hf t)).symm
  refine integral_congr_ae (Eventually.of_forall fun y =>
    integral_congr_ae (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [real_inner_comm y x,mul_right_comm]

theorem swap_integral (hf : Test f) (hg : Test g) :
    (∫ p, f p.1 * g p.2 ∂incidence) = ∫ p, g p.1 * f p.2 ∂incidence := by
  rw [(identity hf hg).2,(identity hg hf).2,wave_comm hf hg]

theorem ball_integral (hf : Test f) {y : Space} {s : ℝ}
    (hs : 0 < s) (hy : ball y s ⊆ shell) :
    (∫ p, f p.1 * cut y s 1 p.2 ∂incidence) = ∫ z, f z * (slice y s z : ℂ) := by
  obtain ⟨hi,he⟩ := identity hf (one_test hy)
  rw [wave_ball hf hs hy] at hi he
  have hu : Integrable (scalar f y s) := (coeff_integrable hf y hs).integral_prod_right
  have hF : Integrable (𝓕 (scalar f y s)) := by
    have hneg : Integrable (fun t : ℝ => 𝓕⁻ (scalar f y s) (-t)) :=
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.integrable_comp_of_integrable hi
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using hneg
  have e := hu.fourier_fourierInv_eq hF ((scalar_continuous hf y s).continuousAt (x := 0))
  rw [he]
  simpa only [Real.fourier_eq, inner_zero_right,neg_zero,AddChar.map_zero_eq_one,one_smul,
    scalar,coeff,density_zero] using e

private theorem weight {x : Space} {s : ℝ} {g : Space → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ z, |g z| ≤ C) (hx : ball x s ⊆ shell) :
    Test (cut x s (fun z => g z)) :=
  cut_test hx (Complex.continuous_ofReal.measurable.comp hg) (C := C)
    (fun z => by simpa using hb z)

private theorem marginal {x y : Space} {s : ℝ} (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell)
    (g : Space → ℝ) (C : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p, cut x s (fun z => g z) p.1 * cut y s 1 p.2 ∂incidence) =
      ((∫ z in ball x s, g z * slice y s z : ℝ) : ℂ) := by
  rw [ball_integral (weight hg hb hx) hs hy, ← integral_complex_ofReal,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h : z ∈ ball x s <;> simp [cut,h]

theorem first {x y : Space} {s : ℝ} (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell)
    (g : Space → ℝ) (C : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p in ball x s ×ˢ ball y s, g p.1 ∂incidence) =
      ∫ z in ball x s, g z * slice y s z := by
  apply Complex.ofReal_injective
  rw [← marginal hs hx hy _ C hg hb, ← integral_complex_ofReal,
    ← integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases h₁ : p.1 ∈ ball x s <;> by_cases h₂ : p.2 ∈ ball y s <;> simp [cut,h₁,h₂]

theorem second {x y : Space} {s : ℝ} (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell)
    (g : Space → ℝ) (C : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ C) :
    (∫ p in ball x s ×ˢ ball y s, g p.2 ∂incidence) =
      ∫ z in ball y s, g z * slice x s z := by
  apply Complex.ofReal_injective
  rw [← marginal hs hy hx _ C hg hb,swap_integral (weight hg hb hy) (one_test hx),
    ← integral_complex_ofReal,← integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases h₁ : p.1 ∈ ball x s <;> by_cases h₂ : p.2 ∈ ball y s <;> simp [cut,h₁,h₂]

end Incidence

open HeightArc.Smooth

theorem incidence_fourier {f g : Space → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) (hgB : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C)
    (hf0 : ∀ z ∉ shell, f z = 0) (hg0 : ∀ z ∉ shell, g z = 0) :
    Integrable (localIntegral f g) ∧
      (∫ p, f p.1 * g p.2 ∂incidence) = ∫ t, localIntegral f g t :=
  Incidence.identity ⟨hf,hfB,hf0⟩ ⟨hg,hgB,hg0⟩

/-- Every pair of balls inside the annulus uses the same incidence measure.
Their centers need not be perpendicular. -/
def slices (x y : Space) (s : ℝ) (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell) : Slices x y s where
  Λ := incidence.restrict (ball x s ×ˢ ball y s)
  finite := inferInstance
  support := by
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball),
      ae_restrict_of_ae incidence_support] with p hp hi
    exact ⟨hp.1,hp.2,hi.2.2⟩
  first := Incidence.first hs hx hy
  second := Incidence.second hs hx hy

theorem slices_le_incidence (x y : Space) (s : ℝ) (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell) :
    (slices x y s hs hx hy).Λ ≤ incidence := Measure.restrict_le_self

theorem slices_mono (x y : Space) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell)
    (hx' : ball x r ⊆ shell) (hy' : ball y r ⊆ shell) (h : s ≤ r) :
    (slices x y s hs hx hy).Λ ≤ (slices x y r hr hx' hy').Λ :=
  Measure.restrict_mono (Set.prod_mono (ball_subset_ball h) (ball_subset_ball h)) le_rfl

private theorem ae_cut {x : Space} {s : ℝ} {f : Space → ℂ}
    (hf0 : ∀ z ∉ closedBall x s, f z = 0) : Incidence.cut x s f =ᵐ[volume] f := by
  have he : ∀ᵐ z ∂volume, z ∉ sphere x s := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using (volume : Measure Space).addHaar_sphere x s
  filter_upwards [he] with z hz
  by_cases h : z ∈ ball x s
  · exact indicator_of_mem h _
  have h' : z ∉ closedBall x s := by
    rw [mem_sphere] at hz
    rw [mem_ball] at h
    rw [mem_closedBall]
    exact not_le.mpr ((le_of_not_gt h).lt_of_ne (Ne.symm hz))
  exact (indicator_of_notMem h _).trans (hf0 _ h').symm

/-- A boundary-tolerant version for the restricted measure. Cutting the
weights to the open balls changes the oscillatory integral only on a
Lebesgue null set, even if values on the boundary are arbitrary. -/
theorem slices_fourier (x y : Space) (s : ℝ) (hs : 0 < s)
    (hx : ball x s ⊆ shell) (hy : ball y s ⊆ shell) {f g : Space → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) (hgB : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C)
    (hf0 : ∀ z ∉ closedBall x s, f z = 0) (hg0 : ∀ z ∉ closedBall y s, g z = 0) :
    Integrable (localIntegral f g) ∧
      (∫ p, f p.1 * g p.2 ∂(slices x y s hs hx hy).Λ) = ∫ t, localIntegral f g t := by
  obtain ⟨_,hf'⟩ := hfB
  obtain ⟨_,hg'⟩ := hgB
  obtain ⟨hi,he⟩ := Incidence.identity (Incidence.cut_test hx hf hf')
    (Incidence.cut_test hy hg hg')
  have h : Incidence.wave (Incidence.cut x s f) (Incidence.cut y s g) = localIntegral f g := by
    ext1 t
    apply integral_congr_ae
    change ∀ᵐ p ∂(volume : Measure Space).prod volume, _
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_cut hf0),
      Measure.quasiMeasurePreserving_snd.ae (ae_cut hg0)] with p hp hp'
    rw [hp,hp']
  rw [h] at hi he
  refine ⟨hi, Eq.trans ?_ he⟩
  change (∫ p in ball x s ×ˢ ball y s, f p.1 * g p.2 ∂incidence) = _
  rw [← integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases h₁ : p.1 ∈ ball x s <;> by_cases h₂ : p.2 ∈ ball y s <;>
    simp [Incidence.cut,h₁,h₂]

end FiniteBorsuk.Height
