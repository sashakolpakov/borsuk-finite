module

public import FiniteBorsuk.HeightArcSwap

/-!
One-coordinate operators on a height cube, with exact L² cost.
The row bound is uniform in its position within the interval.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace FiniteBorsuk.HeightArc.Smooth
open Height

abbrev Kernel1 := ℝ → ℝ → ℝ → ℂ

structure Rows (h d : ℝ) (K : Kernel1) : Prop where
  nonneg : 0 ≤ d
  measurable : ∀ a, Measurable (Function.uncurry (K a))
  bounded : ∃ m : ℝ, 0 ≤ m ∧ ∀ a z, z ∈ Ico a (a+h) → ∀ u, ‖K a z u‖ ≤ m
  energy : ∀ a z, z ∈ Ico a (a+h) →
    (∫ u in Ico a (a+h), ‖K a z u‖^2) ≤ d^2/h

def meanK (h : ℝ) : Kernel1 := fun _ _ _ => (h:ℂ)⁻¹
def primK (h : ℝ) : Kernel1 := fun a => ramp a h

variable {h d : ℝ} {K : Kernel1}

theorem mean_rows (hp : 0 < h) : Rows h 1 (meanK h) := by
  refine ⟨zero_le_one, fun _ => measurable_const, ⟨h⁻¹,by positivity,?_⟩,?_⟩
  · intro a z _ u
    simp [meanK,Complex.norm_real,Real.norm_of_nonneg hp.le]
  · intro a z _
    simp only [meanK,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
      setIntegral_const,smul_eq_mul,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hp.le]
    exact le_of_eq (by field_simp)

theorem prim_rows (hp : 0 < h) : Rows h (h/2) (primK h) := by
  refine ⟨by positivity,fun _ => measurable_ramp _ _,⟨1,zero_le_one,fun _ _ hz => norm_ramp hp hz⟩,?_⟩
  intro a z hz
  exact (ramp_row hp hz).trans_eq (by field_simp; ring)

def lineOp (a : Corner) (h : ℝ) (i : Fin 9) (K : Kernel1) (f : Space → ℂ) (z : Space) :=
  ∫ u in Ico (a i) (a i+h), K (a i) (z i) u * f (put i z u)

theorem line_measurable (a : Corner) (i : Fin 9) (hk : Rows h d K)
    {f : Space → ℂ} (hf : Measurable f) : Measurable (lineOp a h i K f) := by
  let G := fun z : Space => fun u => K (a i) (z i) u * f (put i z u)
  have m : Measurable (Function.uncurry G) :=
    ((hk.measurable (a i)).comp (f:=fun p : Space × ℝ => (p.1 i,p.2)) (by fun_prop)).mul
      (hf.comp (measurable_put i))
  exact (m.stronglyMeasurable.integral_prod_right (f:=G)
    (ν:=volume.restrict (Ico (a i) (a i+h)))).measurable

theorem line_bound (hp : 0 < h) (hk : Rows h d K) {f : Space → ℂ}
    {b : ℝ} (hb : ∀ z, ‖f z‖ ≤ b) :
    ∃ C : ℝ, ∀ (a : Corner) (i : Fin 9) z, z ∈ cube a h →
      ‖lineOp a h i K f z‖ ≤ C := by
  obtain ⟨m,hm,hm'⟩ := hk.bounded
  refine ⟨m*b*h,fun a i z hz => ?_⟩
  have e := norm_setIntegral_le_of_norm_le_const
    (μ:=volume) (s:=Ico (a i) (a i+h)) (f:=fun u => K (a i) (z i) u * f (put i z u))
    (C:=m*b) measure_Ico_lt_top (fun u _ => by
      rw [norm_mul]
      exact mul_le_mul (hm' _ _ (cube_iff.mp hz i) u) (hb _) (norm_nonneg _) hm)
  rwa [Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hp.le] at e

theorem cs_row {f g : ℝ → ℂ} {μ : Measure ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ r, f r * g r ∂μ‖^2 ≤ (∫ r, ‖f r‖^2 ∂μ) * ∫ r, ‖g r‖^2 ∂μ := by
  have h : (∫ r, ‖f r‖ * ‖g r‖ ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
    simp only [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by simp) hf.aestronglyMeasurable,lpNorm_eq_integral_norm_rpow_toReal
      (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp) hg.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat,one_div] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (f:=f) (g:=g) (μ:=μ)
        (by simpa using hf) (by simpa using hg)
  have h' := norm_integral_le_integral_norm (μ:=μ) (fun r => f r*g r)
  simp only [norm_mul] at h'
  rw [← norm_sq hf.aestronglyMeasurable,← norm_sq hg.aestronglyMeasurable,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h'.trans h) _

theorem line_energy (a : Corner) (i : Fin 9) (hp : 0 < h) (hk : Rows h d K)
    {f : Space → ℂ} (hf : Measurable f) {b : ℝ} (hb : ∀ z, ‖f z‖ ≤ b) :
    (∫ z in cube a h, ‖lineOp a h i K f z‖^2) ≤ d^2 * ∫ z in cube a h, ‖f z‖^2 := by
  let μ := volume.restrict (cube a h)
  let ν := volume.restrict (Ico (a i) (a i+h))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (cube_finite _ _)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  have hf' : Integrable (fun p : Space × ℝ => ‖f p.1‖^2) (μ.prod ν) := by
    refine Integrable.of_bound ((hf.comp measurable_fst).norm.pow_const 2).aestronglyMeasurable
      (b^2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p.1) _
  have hi := (exchange_vol a h i).integrable_comp_of_integrable hf'
  have e := exchange_integral (a:=a) (h:=h) (i:=i) hf'
  simp only [setIntegral_const,smul_eq_mul,Real.volume_real_Ico,add_sub_cancel_left,
    max_eq_left hp.le,integral_const_mul] at e
  have g : Integrable (fun z => ∫ r, ‖f (put i z r)‖^2 ∂ν) μ := by
    simpa only [Function.comp_apply,exchange_apply] using hi.integral_prod_left
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (g.const_mul (d^2/h)) ?_).trans_eq ?_
  · obtain ⟨m,_,hm⟩ := hk.bounded
    filter_upwards [ae_restrict_mem (μ:=volume) (measurable_cube a h)] with z hz
    have hK : MemLp (K (a i) (z i)) 2 ν :=
      MemLp.of_bound ((hk.measurable _).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable m
        (Eventually.of_forall (hm _ _ (cube_iff.mp hz i)))
    have hL : MemLp (fun r => f (put i z r)) 2 ν :=
      MemLp.of_bound (hf.comp ((measurable_put i).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable b
        (Eventually.of_forall fun _ => hb _)
    exact (cs_row hK hL).trans (mul_le_mul_of_nonneg_right
      (hk.energy _ _ (cube_iff.mp hz i)) (by positivity))
  · unfold μ ν
    rw [integral_const_mul,← e]
    field_simp

end FiniteBorsuk.HeightArc.Smooth
