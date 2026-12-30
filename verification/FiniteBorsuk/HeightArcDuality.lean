module

public import FiniteBorsuk.HeightArcRow

/-! Axis-exchange identity and the exact multiplier for a single cube. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

def lineDual (a : Corner) (h : ℝ) (i : Fin 9) (K : Kernel1) (φ : Space → ℂ) (z : Space) :=
  ∫ u in Ico (a i) (a i+h), K (a i) u (z i) * φ (put i z u)

variable {h d : ℝ} {K : Kernel1} {f : Space → ℂ} {b : ℝ}

theorem line_duality (a : Corner) (i : Fin 9) (hk : Rows h d K)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ b)
    {φ : Space → ℂ} (hφ : Measurable φ) (hφ' : ∀ z, ‖φ z‖ = 1) :
    IntegrableOn (fun z => f z * lineDual a h i K φ z) (cube a h) ∧
    (∫ z in cube a h, lineOp a h i K f z * φ z) =
      ∫ z in cube a h, f z * lineDual a h i K φ z := by
  let μ := volume.restrict (cube a h)
  let ν := volume.restrict (Ico (a i) (a i+h))
  let L := fun p : Space × ℝ => K (a i) (p.1 i) p.2 * f (put i p.1 p.2) * φ p.1
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (cube_finite _ _)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  have hl : Measurable L :=
    (((hk.measurable (a i)).comp (f:=fun p : Space × ℝ => (p.1 i,p.2)) (by fun_prop)).mul
      (hf.comp (measurable_put i))).mul (hφ.comp measurable_fst)
  obtain ⟨m,hm,he⟩ := hk.bounded
  have hi : Integrable L (μ.prod ν) := by
    apply Integrable.of_bound hl.aestronglyMeasurable (m*b)
    have ha : ∀ᵐ z ∂μ, z ∈ cube a h := ae_restrict_mem (measurable_cube a h)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    simp only [L,norm_mul,hφ',mul_one]
    exact mul_le_mul (he _ _ (cube_iff.mp hp i) _) (hb _) (norm_nonneg _) hm
  have e (z : Space) : (∫ r in Ico (a i) (a i+h), L (put i z r, z i)) =
      f z * lineDual a h i K φ z := by
    rw [lineDual,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [L,put_replace,put_same,put_self]
    ring
  constructor
  · have h' := ((exchange_vol a h i).integrable_comp_of_integrable hi).integral_prod_left
    simp only [Function.comp_apply,exchange_apply,e] at h'
    exact h'
  · simp only [lineOp,← integral_mul_const]
    refine (exchange_integral (a:=a) (h:=h) (i:=i) hi).trans ?_
    simp only [e]

theorem line_preserves (a : Corner) (i : Fin 9) (hp : 0 < h)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ b) :
    (∫ z in cube a h, lineOp a h i (meanK h) f z) = ∫ z in cube a h, f z := by
  have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc (z : Space) : lineDual a h i (meanK h) (fun _ => 1) z = 1 := by
    simp only [lineDual,meanK,mul_one,setIntegral_const,Real.volume_real_Ico,add_sub_cancel_left,
      max_eq_left hp.le,Complex.real_smul,mul_inv_cancel₀ hne]
  simpa only [hc,mul_one] using (line_duality a i (mean_rows hp) hf hb
    (φ:=fun _ => (1:ℂ)) measurable_const (fun _ => norm_one)).2

def waveAt (t : ℝ) (w z : Space) := osc (t*⟪z,w⟫)
def freq (i : Fin 9) (t : ℝ) (w : Space) := 2 * Real.pi * Complex.I * t * w i

theorem wave_measurable (t : ℝ) (w : Space) : Measurable (waveAt t w) := by
  unfold waveAt osc
  fun_prop

theorem wave_unit (t : ℝ) (w z : Space) : ‖waveAt t w z‖ = 1 := osc_unit _

theorem wave_deriv (t : ℝ) (i : Fin 9) (w z : Space) (r : ℝ) :
    HasDerivAt (fun u => waveAt t w (put i z u)) (freq i t w * waveAt t w (put i z r)) r := by
  have h : HasDerivAt (fun u => t*⟪put i z u,w⟫) (t*w i) r := by
    simp_rw [put_inner]
    simpa only [one_mul] using ((((hasDerivAt_id' r).sub_const (z i)).mul_const (w i)).const_add
      ⟪z,w⟫).const_mul t
  convert (h.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp using 1
  · rfl
  unfold freq waveAt osc
  push_cast
  ring

theorem multiplier (a : Corner) (i : Fin 9) (hp : 0 < h)
    (t : ℝ) (w : Space) {z : Space} (hz : z ∈ cube a h) :
    waveAt t w z - lineDual a h i (meanK h) (waveAt t w) z =
      -freq i t w * lineDual a h i (primK h) (waveAt t w) z := by
  have e := ramp_phase hp (show z i ∈ Ico (a i) (a i+h) from cube_iff.mp hz i)
    (wave_deriv t i w z)
  simpa only [lineDual,meanK,primK,integral_const_mul,put_same] using e.symm

end FiniteBorsuk.HeightArc.Smooth
