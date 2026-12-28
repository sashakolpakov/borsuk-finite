module

public import FiniteBorsuk.MatrixNoiseDigits

/-!
# Factorization of the unmarked level measure

At grid level j the state is obtained from independent Haar samples of
the chart and the additive noise source and a uniform real point.
The finite readings determine the full law on the compact state space.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Layout

open Pivot.Mesh MeasureTheory Filter FiniteBorsuk.RealTransfer
open scoped Classical ENNReal
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] baseMetric baseMeas stateMetric stateMeas residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ b : ℕ} (D : Layout k ℓ b) {A : Domain k ℓ} (hA : A.residues = D.residues)

theorem region_probability (A : Domain k ℓ) : IsProbabilityMeasure (Gauss.uniform A.region) := by
  have h := ENNReal.toReal_pos_iff.mp A.positive
  refine ⟨?_⟩
  rw [Gauss.uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h.1.ne' h.2.ne]

theorem continuous_sample (j : ℕ) :
    Continuous (fun p : (Base k b × Base k ℓ) × Pivot.Mesh.Space k ℓ =>
      put p.2 (D.noisy j p.1.1 p.1.2)) :=
  continuous_put.comp (continuous_snd.prodMk ((D.continuous_noisy j).comp continuous_fst))

private theorem put_obs {x : Pivot.Mesh.Space k ℓ} (hx : x ∈ A.region)
    (z : ↥(coherent k ℓ)) (s : ℕ) :
    observe s (put x z) = (x, visible (z.val s)) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [observe, put, Set.projIcc_of_mem _ (abs_le.mp (A.bound x hx i))]

include hA in
private theorem noisy_average {j s : ℕ} (hs : j ≤ s)
    (f : BoundedContinuousFunction (Observation k ℓ) ℝ) :
    (∫ p, f (observe s (put p.2 (D.noisy j p.1.1 p.1.2)))
      ∂((law k b).prod (law k ℓ)).prod (Gauss.uniform A.region)) =
      Coding.average A (A.allowed j s) f := by
  let := region_probability A
  let g (t : Digits k ℓ s) := (volume A.region).toReal⁻¹ *
    (∫ x in A.region, Coding.test f t x)
  have hi : Integrable (fun p => f (observe s (put p.2 (D.noisy j p.1.1 p.1.2))))
      (((law k b).prod (law k ℓ)).prod (Gauss.uniform A.region)) :=
    Integrable.of_bound
      ((f.continuous.comp ((observe_continuous s).comp (D.continuous_sample j))).aestronglyMeasurable)
      ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hinner (p : Base k b × Base k ℓ) :
      (∫ x, f (observe s (put x (D.noisy j p.1 p.2))) ∂Gauss.uniform A.region) =
      g ((D.noisy j p.1 p.2).val s) := by
    rw [Gauss.uniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    unfold g
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem A.measurable] with x hx
    rw [put_obs hx]
    rfl
  rw [integral_prod _ hi]
  simp_rw [hinner]
  rw [D.integral_noisy hA hs g]
  unfold g Coding.average
  rw [← Finset.mul_sum, measureReal_def]
  ring

include hA in
/-- At level j the real point, the chart parameters and the unrestricted
additive noise can be drawn independently. -/
theorem level_noise (j : ℕ) :
    MeasurePreserving (fun p : (Base k b × Base k ℓ) × Pivot.Mesh.Space k ℓ =>
      put p.2 (D.noisy j p.1.1 p.1.2))
      (((law k b).prod (law k ℓ)).prod (Gauss.uniform A.region))
      ((coding A).level j : Measure (State k ℓ)) := by
  let := region_probability A
  let ν := ((law k b).prod (law k ℓ)).prod (Gauss.uniform A.region)
  let π := fun p : (Base k b × Base k ℓ) × Pivot.Mesh.Space k ℓ =>
    put p.2 (D.noisy j p.1.1 p.1.2)
  have hc : Continuous π := D.continuous_sample j
  let P : ProbabilityMeasure (State k ℓ) :=
    ⟨ν.map π, (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance⟩
  refine ⟨hc.measurable, ?_⟩
  change (P : Measure (State k ℓ)) = _
  apply congrArg (fun m : ProbabilityMeasure (State k ℓ) => m.toMeasure)
  refine @probability_eq_of_levels (State k ℓ) _ _ (fun _ => Observation k ℓ)
    (fun _ => inferInstance) (fun i => observe (j+i)) (fun _ => observe_continuous _)
    (fun _ _ h => observe_nested _ _ (Nat.add_le_add_left h _)) ?_
    _ _ (fun _ => inferInstance) (fun _ => inferInstance) P ((coding A).level j) ?_
  · intro x y h
    exact observe_separate x y fun i => observe_nested i (j+i) (Nat.le_add_left _ _) x y (h i)
  · intro i
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hs := Nat.le_add_right j i
    refine Eq.trans ?_ (((coding A).level_average hs f).symm)
    change (∫ y, f y ∂(ν.map π).map (observe (j+i))) = _
    rw [integral_map (observe_continuous (j+i)).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
      integral_map (f := fun y => f (observe (j+i) y)) hc.measurable.aemeasurable
        (f.continuous.comp (observe_continuous (j+i))).aestronglyMeasurable]
    exact D.noisy_average hA hs f

end FiniteBorsuk.MatrixModel.Split.Layout
