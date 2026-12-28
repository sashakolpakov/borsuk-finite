module

public import FiniteBorsuk.MatrixDetDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Integrable characteristic-function moments

The weighted characteristic function is bounded by a product of
one-dimensional Cauchy kernels. The product has integral π^h.
All comparisons use integer powers, so no roots or rounding are needed.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Filter

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k h r ℓ J j : ℕ} {φ : (Fin h → ℝ) → ℂ}

private lemma weighted_decay {x : ℝ} {z : ℂ} {R : ℕ}
    (hx : 0 ≤ x) (hd : ‖z‖^8 * (1+x)^R ≤ 1) (he : (j+h)*8 ≤ R) :
    ‖z * (x:ℂ)^j‖ * (1+x)^h ≤ 1 := by
  have h₁ : ‖z‖ * (1+x)^(j+h) ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) zero_le_one (show 8 ≠ (0:ℕ) by decide)).mp
    rw [one_pow,mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right hx) he) (by positivity)).trans hd
  rw [pow_add,← mul_assoc] at h₁
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg z))
    (by positivity)).trans h₁

/-- Pointwise majorant for every moment satisfying 8(j+h) ≤ R. -/
theorem moment_majorant {R : ℕ} (v : Fin h → ℝ) (z : ℂ)
    (hd : ‖z‖^8 * (1 + ∑ i, v i ^ 2)^R ≤ 1) (he : (j+h)*8 ≤ R) :
    ‖z * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j‖ ≤ ∏ i, (1 + v i ^ 2)⁻¹ := by
  have hx : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hp : 0 < ∏ i, (1 + v i ^ 2) := prod_pos fun _ _ => by positivity
  have hprod : (∏ i, (1 + v i ^ 2)) ≤ (1 + ∑ i, v i ^ 2)^h := by
    calc
      _ ≤ ∏ _i : Fin h, (1 + ∑ i, v i ^ 2) := by
        refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        exact add_le_add_right (single_le_sum (f := fun i => v i ^ 2)
          (fun i _ => sq_nonneg _) (mem_univ i)) _
      _ = _ := by simp
  rw [prod_inv_distrib,← one_div,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (weighted_decay hx hd he)

/-- The decay power alone suffices, regardless of how it was obtained. -/
theorem moment_bounds_of_decay {R : ℕ} (hJ : 16*J ≤ R) (hh : h ≤ J)
    (hm : Measurable φ) (hd : ∀ v, ‖φ v‖^8 * (1 + ∑ i, v i ^ 2)^R ≤ 1)
    (j : ℕ) (hj : j ≤ J) :
    Integrable (fun v => φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j) volume ∧
      (∫ v, ‖φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j‖) ≤ Real.pi ^ h := by
  let f (v : Fin h → ℝ) := φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j
  let g (v : Fin h → ℝ) := ∏ i, (1 + v i ^ 2)⁻¹
  have hf : Measurable f := by
    have hc : Continuous (fun v : Fin h → ℝ => ((∑ i, v i ^ 2 : ℝ) : ℂ)^j) := by fun_prop
    exact hm.mul hc.measurable
  have hg : Integrable g volume :=
    Integrable.fintype_prod (μ := fun _ : Fin h => volume)
      (f := fun (_ : Fin h) (x : ℝ) => (1 + x^2)⁻¹) fun _ => integrable_inv_one_add_sq
  have hb (v : Fin h → ℝ) : ‖f v‖ ≤ g v :=
    moment_majorant v (φ v) (hd v) (by omega : (j+h)*8 ≤ R)
  have hi : Integrable f volume := hg.mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hi,(integral_mono hi.norm hg hb).trans_eq ?_⟩
  unfold g
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => (1+x^2)⁻¹),
    integral_univ_inv_one_add_sq,Fintype.card_fin]

/-- Spectral nonconcentration gives all moments needed for Taylor expansion. -/
theorem moment_bounds (_hr : 0 < r) (hJ : 16*J ≤ r*ℓ) (hh : h ≤ J)
    (hm : Measurable φ) (hs : ∀ v, Spectrum k r ℓ (∑ i, v i ^ 2) (φ v))
    (j : ℕ) (hj : j ≤ J) :
    Integrable (fun v => φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j) volume ∧
      (∫ v, ‖φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j‖) ≤ Real.pi ^ h :=
  moment_bounds_of_decay hJ hh hm
    (fun v => (hs v).decay (sum_nonneg fun _ _ => sq_nonneg _)) j hj

end FiniteBorsuk.MatrixModel.Gauss
