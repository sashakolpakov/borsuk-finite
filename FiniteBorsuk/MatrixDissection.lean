module

public import FiniteBorsuk.MatrixMask
public import FiniteBorsuk.MatrixFrequency
public import FiniteBorsuk.RealDissection
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exact dissection of a finite Fourier sum on the matrix torus

Factor each character before summing over the selected pairs. This gives
a product of scalar dissections. In each factor the total mass of the mask
is N² and the Jacobian of the product change of variables is N^(2d).
-/

@[expose] public noncomputable section
open MeasureTheory UnitAddTorus
open scoped Classical
namespace FiniteBorsuk.MatrixModel
open RealTransfer

namespace Pivot

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d N : ℕ}

private def monoWave (k : ℤ) (x : ℝ) : ℂ := fourier k (x : UnitAddCircle)

private lemma cont_wave (k : ℤ) : Continuous (monoWave k) :=
  (fourier k).continuous.comp (AddCircle.continuous_mk' 1)

private lemma integral_wave (k : ℤ) :
    (∫ x in Set.Ico (0 : ℝ) 1, monoWave k x) = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [monoWave, one_div, inv_one, one_smul, zero_add, neg_zero,
    fourier_zero, Pi.single_apply, eq_comm (a := (0 : ℤ))] using h

private def oneCell (N : ℕ) (k : ℤ) (r : Coordinate) (t : ℝ) :=
  Arc.mask N r.val t • monoWave k (Arc.point N r.val t)

private lemma norm_cell (N : ℕ) (k : ℤ) (r : Coordinate) (t : ℝ) :
    ‖oneCell N k r t‖ = Arc.mask N r.val t := by
  have hn : ‖monoWave k (Arc.point N r.val t)‖ = 1 := Circle.norm_coe _
  rw [oneCell, norm_smul, Real.norm_of_nonneg (Arc.mask_bounds _ _ _).1, hn, mul_one]

private lemma cell_meas (N : ℕ) (k : ℤ) (r : Coordinate) :
    Measurable (oneCell N k r) := by
  exact (Arc.mask_measurable N r.val).smul ((cont_wave k).measurable.comp
    (show Measurable (Arc.point N r.val) by unfold Arc.point; fun_prop))

private lemma cell_int (hN : 0 < N) (k : ℤ) (r : Coordinate) :
    Integrable (oneCell N k r) := by
  let I := Set.Icc (-(N : ℝ)) (N : ℝ)
  have hi : Integrable (I.indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  apply hi.mono' (cell_meas N k r).aestronglyMeasurable
  filter_upwards with t
  rw [norm_cell]
  by_cases h : Arc.mask N r.val t = 0
  · rw [h]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hp : (1 : ℝ) ≤ r.val.den := by exact_mod_cast r.val.den_pos
  have ht : t ∈ I := abs_le.mp
    ((le_mul_of_one_le_right (abs_nonneg _) hp).trans (Arc.mask_support hN r.val t h).2)
  rw [Set.indicator_of_mem ht]
  exact (Arc.mask_bounds _ _ _).2

private lemma mean_summable (hN : 0 < N) (k : ℤ) :
    HasSum (fun r : Coordinate => ∫ t, oneCell N k r t)
      (if k = 0 then (N : ℂ)^2 else 0) := by
  have hp : Function.Periodic (monoWave k) 1 := by
    intro x
    simp only [monoWave, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have h := Arc.hasSum_dissection hN hp (fun _ _ => (cont_wave k).integrableOn_Icc)
  rw [integral_wave] at h
  simpa only [oneCell, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_natCast,
    mul_ite, mul_one, mul_zero] using! h

private lemma mass_int (hN : 0 < N) :
    Integrable (fun r : Coordinate => ∫ t, Arc.mask N r.val t) Measure.count := by
  have h := Arc.hasSum_dissection (f := fun _ => (1 : ℝ)) hN
    (fun _ => rfl) (fun _ _ => continuous_const.integrableOn_Icc)
  apply integrable_count_iff.mpr
  refine h.summable.congr fun r => ?_
  simp only [smul_eq_mul, mul_one]
  exact (Real.norm_of_nonneg (integral_nonneg fun t => (Arc.mask_bounds _ _ _).1)).symm


private theorem pi_count (d : ℕ) :
    (Measure.count : Measure (Frequency d)) =
      Measure.pi (fun _ : Fin d => (Measure.count : Measure Coordinate)) := by
  refine Measure.ext_of_singleton fun a => ?_
  simp [Measure.pi_singleton]

private def boxCell (N : ℕ) (w : Fin d → ℤ) (z : Spectrum d) : ℂ :=
  ∏ i, oneCell N (w i) (z.1 i) (z.2 i)

private theorem boxCell_int (hN : 0 < N) (w : Fin d → ℤ) :
    Integrable (boxCell N w) (spectral d) := by
  have hm : Measurable (boxCell N w) := by
    refine measurable_from_prod_countable_right fun r => ?_
    exact Finset.measurable_prod _ fun i _ =>
      (cell_meas N (w i) (r i)).comp (measurable_pi_apply i)
  rw [spectral, integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun r =>
      Integrable.fintype_prod_dep (fun i => cell_int hN (w i) (r i))
  · rw [pi_count]
    apply (Integrable.fintype_prod_dep (fun _ : Fin d => mass_int hN)).congr
    filter_upwards with r
    simp only [boxCell, norm_prod, norm_cell]
    exact (integral_fintype_prod_volume_eq_prod (fun i => Arc.mask N (r i).val)).symm

private theorem boxCell_mean (hN : 0 < N) (w : Fin d → ℤ) :
    (∫ z, boxCell N w z ∂spectral d) = (N : ℂ) ^ (2*d) * (if w = 0 then 1 else 0) := by
  have hi := boxCell_int hN w
  unfold spectral at *
  rw [integral_prod _ hi, pi_count]
  have hj (r : Frequency d) :
      (∫ t, boxCell N w (r,t)) = ∏ i, ∫ t, oneCell N (w i) (r i) t :=
    integral_fintype_prod_volume_eq_prod (fun i => oneCell N (w i) (r i))
  have hk (k : ℤ) : (∫ r : Coordinate, ∫ t, oneCell N k r t ∂volume ∂Measure.count)
      = if k = 0 then (N : ℂ)^2 else 0 := by
    have h := mean_summable hN k
    rw [integral_countable (integrable_count_iff.mpr h.summable.norm)]
    simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul] using
      h.tsum_eq
  simp_rw [hj]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (Measure.count : Measure Coordinate))
    (fun i (r : Coordinate) => ∫ t, oneCell N (w i) r t)]
  simp_rw [hk]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  have hw : (∀ i, w i = 0) ↔ w = 0 := funext_iff.symm
  simp [hw]

def arcPoint (N : ℕ) (z : Spectrum d) : UnitAddTorus (Fin d) :=
  fun i => (points N z i : UnitAddCircle)

private theorem boxCell_eq (N : ℕ) (w : Fin d → ℤ) (z : Spectrum d) :
    boxCell N w z = mask N z • mFourier w (arcPoint N z) := by
  simp only [boxCell, oneCell, Complex.real_smul, Finset.prod_mul_distrib,
    mask, Complex.ofReal_prod]
  rfl


variable {ι : Type*}

private theorem dissection_sum (hN : 0 < N) (F : ι → ι → Fin d → ℤ) (s : Finset ι) :
    (∫ z, mask N z • Torus.exponentialSum F s (arcPoint N z) ∂spectral d) =
      (N : ℝ) ^ (2*d) • ∫ θ : UnitAddTorus (Fin d), Torus.exponentialSum F s θ := by
  rw [Torus.count]
  simp only [Torus.exponentialSum, Finset.smul_sum, ← boxCell_eq]
  rw [integral_finsetSum _ (fun p _ => boxCell_int hN _)]
  simp only [boxCell_mean hN, ← Finset.mul_sum, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  simp

theorem dissection (hN : 0 < N) (F : ι → ι → Fin d → ℤ) (s : Finset ι) :
    (∫ z, mask N z * (Torus.exponentialSum F s (arcPoint N z)).re ∂spectral d) =
      (N : ℝ) ^ (2*d) * ∫ θ : UnitAddTorus (Fin d), (Torus.exponentialSum F s θ).re := by
  have hl : Integrable (fun z => mask N z • Torus.exponentialSum F s (arcPoint N z))
      (spectral d) := by
    simp only [Torus.exponentialSum, Finset.smul_sum, ← boxCell_eq]
    exact integrable_finsetSum _ fun p _ => boxCell_int hN _
  have hr : Integrable (Torus.exponentialSum F s) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun p _ => (mFourier _).continuous)
  have h := (integral_re hl).trans
    ((congrArg Complex.re (dissection_sum hN F s)).trans (by
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact congrArg ((N : ℝ) ^ (2*d) * ·) (integral_re hr).symm :
      ((N : ℝ) ^ (2*d) • ∫ θ : UnitAddTorus (Fin d), Torus.exponentialSum F s θ).re =
        (N : ℝ) ^ (2*d) * ∫ θ : UnitAddTorus (Fin d), (Torus.exponentialSum F s θ).re))
  simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, RCLike.re_to_complex] using h

end Pivot
end FiniteBorsuk.MatrixModel
