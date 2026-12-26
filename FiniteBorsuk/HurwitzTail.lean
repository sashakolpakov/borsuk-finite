module

public import FiniteBorsuk.HurwitzSplit

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Lattice.SectionIntegral

open FiniteBorsuk.Hurwitz.Lattice.Frame

open MeasureTheory Filter Topology Set Metric
open FiniteBorsuk.RealTransfer.System (radii radii_ae radiusMass radiusMass_pos integral_radii)
open scoped Classical Quaternion NNReal

/-! The sixteen-dimensional slice at zero and its normalized radial integral. -/

def tailLaw : Measure Tail := volume.restrict (closedBall 0 1)

instance : IsFiniteMeasure tailLaw := by
  exact isFiniteMeasure_restrict.mpr (measure_closedBall_lt_top).ne

def tailMass : ℝ := 16 * (volume : Measure Tail).real (ball 0 1) * radiusMass 15

theorem tailMass_pos : 0 < tailMass := by
  have hb : 0 < (volume : Measure Tail).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne'
      (measure_ball_lt_top).ne
  exact mul_pos (mul_pos (by norm_num) hb) (radiusMass_pos _)

theorem tail_integral (f : ℝ → ℝ) :
    (∫ w : Tail, (Icc (1/2:ℝ) 1).indicator f ‖w‖ ∂tailLaw) =
      tailMass * ∫ s, f s ∂(radii 15 : Measure ℝ) := by
  let B := Icc (1/2:ℝ) 1
  have hm : MeasurableSet B := measurableSet_Icc
  have hsub : B ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by norm_num) h.1
  have he : (∫ w : Tail, B.indicator f ‖w‖ ∂tailLaw) =
      ∫ w : Tail, B.indicator f ‖w‖ := by
    rw [tailLaw, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ closedBall (0:Tail) 1
    · exact indicator_of_mem hw _
    · dsimp only
      rw [indicator_of_notMem hw,indicator_of_notMem (show ‖w‖ ∉ B from
        fun h => hw (mem_closedBall_zero_iff.mpr h.2))]
  rw [he, integral_fun_norm_addHaar (volume : Measure Tail) (B.indicator f),
    show Module.finrank ℝ Tail = 16 by simp [Tail], show 16-1 = (15 : ℕ) by decide,
    integral_radii]
  have hi : (∫ y in Ioi (0:ℝ), y^15 • B.indicator f y) = ∫ y in B, y^15 * f y := by
    have hfun (x : ℝ) : x^15 • B.indicator f x =
        B.indicator (fun y => y^15 * f y) x := by
      by_cases hx : x ∈ B <;> simp [hx]
    simp_rw [hfun]
    rw [integral_indicator hm, Measure.restrict_restrict_of_subset hsub]
  rw [hi, tailMass, nsmul_eq_mul, smul_eq_mul]
  change _ = _ * ((∫ y in B, y^15 * f y) / _)
  push_cast
  field_simp [(radiusMass_pos 15).ne']

theorem join_zero_norm (w : Tail) : ‖join 0 w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [join_norm,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add]

theorem join_normalize (w : Tail) (hw : 0 < ‖w‖) :
    ∃ b : S, H (axis 0).val b.val = 0 ∧ join 0 w = ‖w‖ • b.val := by
  let b : S := ⟨join 0 (‖w‖⁻¹ • w), by
    rw [mem_sphere_zero_iff_norm,join_zero_norm,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),inv_mul_cancel₀ hw.ne']⟩
  refine ⟨b,?_,?_⟩
  · change H _ (join _ _) = _
    rw [join_H, map_zero]
  · change join 0 w = ‖w‖ • join 0 (‖w‖⁻¹ • w)
    ext ⟨j,k⟩
    cases j using Fin.cases with
    | zero => simp [join]
    | succ j =>
      simp [join, hw.ne']

end FiniteBorsuk.Hurwitz.Lattice.SectionIntegral
