module

public import FiniteBorsuk.HurwitzBeta
public import FiniteBorsuk.HurwitzProfile

/-!
# Quaternionic cap rearrangement

Subtract the threshold on the measured set and majorize by the
positive part on the entire sphere. The beta identity then evaluates
the bound at the prescribed mass.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set WithLp
open scoped Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice.Frame

private lemma unit_moment (e : S) :
    (∫ x : S, ‖H e.val x.val‖^2 ∂angular) = 1/5 := by
  have h := (beta_moment e (le_refl (0:ℝ)) zero_le_one).trans (Profile.excess_integral 0)
  simpa [max_eq_left (sq_nonneg _),Profile.gamma] using h

/-- Mean square of a quaternionic linear functional on the unit sphere. -/
theorem full_moment (e : E) :
    (∫ x : S, ‖H e x.val‖^2 ∂angular) = ‖e‖^2 / 5 := by
  by_cases he : e = 0
  · subst e
    have hb (i : Fin 5) : block 0 i = 0 := map_zero Arc.e.symm
    simp [H,Chart.form,hb]
  have hn := norm_ne_zero_iff.mpr he
  let u : S := ⟨‖e‖⁻¹ • e,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]⟩
  have hu : ‖e‖ • u.val = e := smul_inv_smul₀ hn e
  have hs (x : S) : ‖H e x.val‖^2 = ‖e‖^2 * ‖H u.val x.val‖^2 := by
    have h : H e x.val = ‖e‖ • H u.val x.val := by
      conv_lhs => rw [← hu]
      rw [H,H,← form_smul_left]
      exact congrArg (fun y => Chart.form y (block x.val)) (funext (block_smul _ _))
    rw [h,norm_smul,norm_norm,mul_pow]
  simp_rw [hs]
  rw [integral_const_mul,unit_moment]
  ring

private lemma continuous_proj_sq (e : E) :
    Continuous (fun x : S => ‖H e x.val‖^2) := by
  have h (i : Fin 5) : Continuous (fun x : E => block x i) :=
    Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))
  have hc : Continuous (H e) := by
    unfold H Chart.form
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i)
  exact (hc.comp continuous_subtype_val).norm.pow 2

/-- The upper cap maximizes the integrated squared projection at fixed mass. -/
theorem upper_moment (A : Set S) (hA : MeasurableSet A) (e : S) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : angular.real A = Profile.B s) :
    20 * (∫ x in A, ‖H e.val x.val‖^2 ∂angular) - 4 * angular.real A ≤
      Profile.gamma s := by
  let g (x : S) := ‖H e.val x.val‖^2
  have hg : Continuous g := continuous_proj_sq _
  have hi : Integrable g angular :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hplus : Integrable (fun x => max (g x - s) 0) angular :=
    ((hg.sub continuous_const).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : (∫ x, A.indicator (fun y => g y - s) x ∂angular) ≤
      ∫ x, max (g x - s) 0 ∂angular := by
    apply integral_mono ((hi.sub (integrable_const s)).indicator hA) hplus
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact le_max_left _ _
    · rw [indicator_of_notMem hx]
      exact le_max_right _ _
  rw [integral_indicator hA,integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,he] at hle
  change 20 * (∫ x in A, g x ∂angular) - 4 * angular.real A ≤ _
  rw [he,← Profile.gamma_integral hs,← beta_moment e hs.1 hs.2]
  unfold g at hle ⊢
  linarith

end FiniteBorsuk.Hurwitz.Lattice.Frame
