import FiniteBorsuk.HeightCells

/-! Recovery of the full refined integral up to the omitted volume.
The formula works for a measurable noise space with a probability law
and a bounded spatial field. No finite-support assumption on the
probability law enters this step. -/
noncomputable section
open MeasureTheory Set Filter PointCount Truncation
open scoped Classical
namespace FiniteBorsuk.Height

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {z : Ω → Space} {f : Space → Ω → ℝ}

def localAverage (ν : Measure Ω) (z : Ω → Space) (f : Space → Ω → ℝ) (b : ℝ) (x : Space) :=
  ∫ ω, min (f (x + z ω) ω) b ∂ν

theorem recover {E : Set Space} (fin : volume E ≠ ⊤)
    (hz : Measurable z) (hf : Measurable (Function.uncurry f))
    (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    (support : ∀ᵐ ω ∂ν, ∀ x, x ∉ E → f (x + z ω) ω = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in E, localAverage ν z f b x) = ∫ ω, ∫ x, min (f x ω) b ∂volume ∂ν := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr fin
  have hi := shifted_integrable (U := E) (ν := ν) hz hf h hb
  simp only [localAverage]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [support] with ω hω
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [hω x hx,min_eq_left hb])]
  exact (measurePreserving_add_right volume (z ω)).integral_comp
    (Homeomorph.addRight (z ω)).measurableEmbedding (fun x => min (f x ω) b)

theorem omit_centers {E U L : Set Space} (fin : volume E ≠ ⊤)
    (sub : U ⊆ E) (mU : MeasurableSet U) (loss : E \ U ⊆ L) (fL : volume L ≠ ⊤)
    (hz : Measurable z) (hf : Measurable (Function.uncurry f))
    (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    (support : ∀ᵐ ω ∂ν, ∀ x, x ∉ E → f (x + z ω) ω = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    (∫ ω, ∫ x, min (f x ω) b ∂volume ∂ν) ≤
      (∫ x in U, localAverage ν z f b x) + b * volume.real L := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr fin
  have hi : IntegrableOn (localAverage ν z f b) E :=
    (shifted_integrable (U := E) (ν := ν) hz hf h hb).integral_prod_left
  have pointwise (x : Space) : localAverage ν z f b x ≤ b := by
    let g := fun ω => min (f (x + z ω) ω) b
    have mg : Measurable g :=
      (hf.comp ((measurable_const.add hz).prodMk measurable_id)).min measurable_const
    have hg : Integrable g ν := Integrable.of_bound mg.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g ω from le_min (h _ _).1 hb)]
        exact (min_le_left _ _).trans (h _ _).2)
    have hm := integral_mono hg (integrable_const b) (fun ω => min_le_right _ _)
    rw [integral_const,probReal_univ,one_smul] at hm
    exact hm
  have fin' : volume (E \ U) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset fin
  have : IsFiniteMeasure (volume.restrict (E \ U)) := isFiniteMeasure_restrict.mpr fin'
  rw [← recover fin hz hf h support hb,add_comm,← sub_le_iff_le_add,← setIntegral_sdiff mU hi sub]
  refine (integral_mono (hi.mono_set sdiff_subset) (integrable_const b) pointwise).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono loss fL) hb

end FiniteBorsuk.Height
