module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Restricting both variables in a conditional moment estimate

For the positive exponential the restriction in the second variable
can only decrease the integral. A bound uniform in the first variable
on A then applies to the full restricted pair measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Real

namespace FiniteBorsuk.MatrixModel.Gauss

variable {X : Type*} [MeasurableSpace X] {h : ℕ}

theorem mgf_restricted (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (Z : X × X → Fin h → ℝ)
    (hZ : Measurable Z) (N : ℝ)
    (hmg : ∀ x ∈ A, ∀ v : Fin h → ℝ,
      Integrable (fun y => exp (∑ i, v i * Z (x,y) i)) μ ∧
      (∫ y, exp (∑ i, v i * Z (x,y) i) ∂μ) ≤ exp (N * ∑ i, v i ^ 2)) :
    ∀ v : Fin h → ℝ, Integrable (fun p => exp (∑ i, v i * Z p i))
        ((μ.restrict A).prod (μ.restrict A)) ∧
      (∫ p, exp (∑ i, v i * Z p i) ∂(μ.restrict A).prod (μ.restrict A))
        ≤ exp (N * ∑ i, v i ^ 2) := by
  intro v
  let ν := μ.restrict A
  let f := fun p => exp (∑ i, v i * Z p i)
  let b := exp (N * ∑ i, v i ^ 2)
  have hν : ν ≤ μ := Measure.restrict_le_self
  have ha : ∀ᵐ x ∂ν, x ∈ A := ae_restrict_mem hA
  have hf (p) : 0 ≤ f p := (exp_pos _).le
  have he : ∀ᵐ x ∂ν, (∫ y, f (x,y) ∂ν) ≤ b := by
    filter_upwards [ha] with x hx
    obtain ⟨hi,hl⟩ := hmg x hx v
    exact (integral_mono_measure hν (Eventually.of_forall fun y => hf (x,y)) hi).trans hl
  have hm : AEStronglyMeasurable f (ν.prod ν) := by
    apply Measurable.aestronglyMeasurable
    unfold f
    fun_prop
  have hi : Integrable f (ν.prod ν) := by
    rw [integrable_prod_iff hm]
    refine ⟨ha.mono fun x hx => (hmg x hx v).1.mono_measure hν,
      (integrable_const b).mono' hm.norm.integral_prod_right' ?_⟩
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hf _)] using hx
  refine ⟨hi,?_⟩
  change (∫ p, f p ∂ν.prod ν) ≤ b
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const b) he).trans ?_
  rw [integral_const,smul_eq_mul]
  apply mul_le_of_le_one_left (exp_pos _).le
  rw [show ν = _ from rfl,measureReal_restrict_apply_univ]
  exact measureReal_le_one

end FiniteBorsuk.MatrixModel.Gauss
