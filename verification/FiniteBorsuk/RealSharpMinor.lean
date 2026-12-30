module

public import FiniteBorsuk.Sampling
public import FiniteBorsuk.RealArcs
public import Mathlib.RingTheory.Int.Basic

/-!
# Weighted lattice sums in dimension at least seven

A nonorthogonal support kills the constant Fourier coefficient. On a
scaled arc with center r the weighted sum has a common integrable bound
in terms of r.den and the scaled displacement t.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Classical

namespace FiniteBorsuk.RealSharp.Arc
open FiniteBorsuk.RealTransfer.Arc

variable {d : ℕ} {S : Finset ℤ}

/-- Normalization by N to the power twice the dimension. -/
def boxSum (N : ℕ) (v : (Fin d → S) → ℂ) (θ : ℝ) : ℂ :=
  (∑ x, ∑ y, v x * v y * Sampling.phase θ x y) / (N : ℂ) ^ (2 * d)

theorem phase_wave (θ : ℝ) (x y : Fin d → S) :
    Sampling.phase θ x y = Sampling.wave (∑ i, (x i : ℤ) * (y i : ℤ)) θ := by
  rw [Sampling.phase, Sampling.wave, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  ring

theorem boxSum_continuous (N : ℕ) (v : (Fin d → S) → ℂ) :
    Continuous (boxSum N v) := by
  unfold boxSum
  simp only [phase_wave]
  exact (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (Sampling.wave_continuous _)).div_const _

theorem boxSum_periodic (N : ℕ) (v : (Fin d → S) → ℂ) :
    Function.Periodic (fun θ => (boxSum N v θ).re) 1 := by
  intro θ
  simp only [boxSum, phase_wave, Sampling.wave, AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem integral_wave {k : ℤ} (hk : k ≠ 0) :
    (∫ θ in Set.Ico (0 : ℝ) 1, Sampling.wave k θ) = 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [Sampling.wave, one_div, inv_one, one_smul, zero_add, neg_zero,
    fourier_zero, Pi.single_apply, ite_eq_right hk.symm] using h

private theorem integrable_Ico {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  hf.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

/-- Nonzero dot products on the support force the entire complex integral to vanish. -/
theorem boxSum_integral_complex (N : ℕ) (v : (Fin d → S) → ℂ)
    (hne : ∀ x y, v x ≠ 0 → v y ≠ 0 → (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0) :
    (∫ θ in Set.Ico (0 : ℝ) 1, boxSum N v θ) = 0 := by
  simp only [boxSum, phase_wave]
  rw [integral_div]
  have hc (x y : Fin d → S) :
      Continuous (fun θ => v x * v y * Sampling.wave (∑ i, (x i : ℤ) * (y i : ℤ)) θ) :=
    continuous_const.mul (Sampling.wave_continuous _)
  rw [integral_finsetSum _ (fun x _ =>
    integrable_Ico (continuous_finsetSum _ fun y _ => hc x y))]
  suffices ∀ x, (∫ θ in Set.Ico (0 : ℝ) 1, ∑ y,
      v x * v y * Sampling.wave (∑ i, (x i : ℤ) * (y i : ℤ)) θ) = 0 by
    simp only [this, Finset.sum_const_zero, zero_div]
  intro x
  rw [integral_finsetSum _ (fun y _ => integrable_Ico (hc x y))]
  apply Finset.sum_eq_zero
  intro y _
  rw [integral_const_mul]
  by_cases hx : v x = 0
  · rw [hx, zero_mul, zero_mul]
  by_cases hy : v y = 0
  · rw [hy, mul_zero, zero_mul]
  rw [integral_wave (hne x y hx hy), mul_zero]

theorem boxSum_integral (N : ℕ) (v : (Fin d → S) → ℂ)
    (hne : ∀ x y, v x ≠ 0 → v y ≠ 0 → (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0) :
    (∫ θ in Set.Ico (0 : ℝ) 1, (boxSum N v θ).re) = 0 := by
  exact (integral_re (integrable_Ico (boxSum_continuous N v))).trans
    (congrArg Complex.re (boxSum_integral_complex N v hne))

/-- The sharper squared bound on every arc, before inserting its mask. -/
theorem boxSum_arc {B : ℝ} {N : ℕ} (hN : 0 < N)
    (v : (Fin d → S) → ℂ) (hv : ∀ x, ‖v x‖ ≤ B)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ N)
    (r : ℚ) (t : ℝ) (ha : point N r t ∈ arc N r) :
    ((r.den : ℝ) * (1 + ‖t‖)) ^ d * ‖boxSum N v (point N r t)‖ ^ 2 ≤
      (Sampling.sampleConstant 1 * (2 * 1 + 1)^2)^d * B^4 := by
  let β := point N r t - (r : ℝ)
  have hp : point N r t = (r.num : ℝ) / r.den + β := by
    rw [← Rat.cast_def]
    exact (add_sub_cancel _ _).symm
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    apply IsCoprime.symm
    exact Int.isCoprime_iff_nat_coprime.mpr r.reduced
  have hh : Sampling.height N r.den β = (r.den : ℝ) * (1 + ‖t‖) := by
    unfold Sampling.height β
    rw [Real.norm_eq_abs, ← point_dist hN r t]
    ring
  rw [← hh]
  exact Sampling.minor_arc_normalized zero_le_one r.den_pos ha.1 hcop hp ha.2
    (fun i hi => by rw [one_mul]; exact hbox i hi) d v v hv hv

/-- A product majorant, uniform in N and the support, for arc dissection. -/
theorem boxSum_bound (hd : 7 ≤ d) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Finset ℤ} {N : ℕ}, 0 < N →
      ∀ v : (Fin d → S) → ℂ, (∀ x, ‖v x‖ ≤ B) → (∀ i ∈ S, |(i : ℝ)| ≤ N) →
      ∀ (r : ℚ) (t : ℝ), ‖mask N r t * (boxSum N v (point N r t)).re‖ ≤
        C * (((r.den : ℝ)^3)⁻¹ * ((1 + ‖t‖)^3)⁻¹) := by
  let A := (Sampling.sampleConstant 1 * (2 * 1 + 1)^2)^d
  have hA : 0 ≤ A := by unfold A Sampling.sampleConstant; positivity
  refine ⟨Real.sqrt A * B^2, mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hB _), ?_⟩
  intro S N hN v hv hbox r t
  unfold mask
  split
  next hm =>
    rw [one_mul, Real.norm_eq_abs]
    apply le_trans (Complex.abs_re_le_norm _)
    let H := (r.den : ℝ) * (1 + ‖t‖)
    have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast r.den_pos) (le_add_of_nonneg_right (norm_nonneg _))
    have hpos : 0 < H := zero_lt_one.trans_le hH
    have hsq : (‖boxSum N v (point N r t)‖ * H^3)^2 ≤ A * B^4 := by
      rw [mul_pow, ← pow_mul, mul_comm]
      apply le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hH (by omega : 3 * 2 ≤ d)) (sq_nonneg _))
      exact boxSum_arc hN v hv hbox r t (cell_subset N r hm)
    have h := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul hA, show B^4 = (B^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
    have he : ((r.den : ℝ)^3)⁻¹ * ((1 + ‖t‖)^3)⁻¹ = (H^3)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
    rw [he, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hpos _)).mpr h
  next =>
    rw [zero_mul, norm_zero]
    positivity



variable {n : ℕ} (grid : Fin n ↪ (Fin d → S))
    (s : Finset (Fin n)) (N : ℕ) (c : ℝ)

def boxWeights (x : Fin d → S) : ℂ :=
  if x ∈ s.map grid then ((c * N^d / n : ℝ) : ℂ) else 0

theorem boxWeights_bound {B : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : c * N^d / n ≤ B) (x : Fin d → S) :
    ‖boxWeights grid s N c x‖ ≤ B := by
  unfold boxWeights
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact h
  · rwa [norm_zero]

theorem boxWeights_support
    (hs : ∀ i ∈ s, ∀ j ∈ s, (∑ k, (grid i k : ℤ) * (grid j k : ℤ) : ℤ) ≠ 0)
    (x y : Fin d → S) (hx : boxWeights grid s N c x ≠ 0) (hy : boxWeights grid s N c y ≠ 0) :
    (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0 := by
  have hm (z : Fin d → S) (hz : boxWeights grid s N c z ≠ 0) : z ∈ s.map grid := by
    by_contra hn
    exact hz (ite_eq_right hn)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hm x hx)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (hm y hy)
  exact hs i hi j hj

theorem boxWeights_sum (hN : 0 < N) (θ : ℝ) :
    (boxSum N (boxWeights grid s N c) θ).re =
      ((n : ℝ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ s, c^2 * (Sampling.phase θ (grid i) (grid j)).re := by
  let E := s.map grid
  have hx (x : Fin d → S) (he : x ∉ E) : boxWeights grid s N c x = 0 := ite_eq_right he
  have h (x : Fin d → S) (he : x ∈ E) :
      boxWeights grid s N c x = ((c * N^d / n : ℝ) : ℂ) := ite_eq_left he
  let F (x y : Fin d → S) := boxWeights grid s N c x * boxWeights grid s N c y *
    Sampling.phase θ x y
  have hs : (∑ x, ∑ y, F x y) = ∑ x ∈ E, ∑ y ∈ E, F x y := by
    symm
    trans ∑ x ∈ E, ∑ y, F x y
    · refine Finset.sum_congr rfl fun x _ =>
        Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp [F, hx y hy]
    · exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx' => by simp [F, hx x hx']
  change ((∑ x, ∑ y, F x y) / (N : ℂ) ^ (2*d)).re = _
  rw [hs]
  simp only [E, Finset.sum_map, Finset.sum_div, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  unfold F
  rw [h _ (Finset.mem_map_of_mem grid hi), h _ (Finset.mem_map_of_mem grid hj)]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.div_ofReal_re, Complex.re_ofReal_mul]
  rw [mul_comm 2 d, pow_mul]
  field_simp

end FiniteBorsuk.RealSharp.Arc
