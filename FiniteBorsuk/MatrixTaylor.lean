module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment cancellation for a flat Laplace transform

Subtract the Taylor polynomial of degree strictly less than j. On the
positive half-line the absolute remainder is bounded by the first omitted
term. Dividing by the j-th power of the Laplace parameter therefore gives
an integrable majorant using only the j-th absolute moment. Dominated
convergence recovers the signed moment, which vanishes by flatness.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss

private def remExp : ℕ → ℝ → ℝ
  | 0, u => Real.exp (-u)
  | j + 1, u => remExp j u - (-u)^j / j.factorial

private theorem remExp_zero (j : ℕ) : remExp (j+1) 0 = 0 := by
  induction j with
  | zero => simp [remExp]
  | succ j ih => rw [remExp, ih]; simp

private theorem remExp_deriv (j : ℕ) (u : ℝ) :
    HasDerivAt (remExp (j+1)) (-remExp j u) u := by
  induction j with
  | zero =>
    convert! (hasDerivAt_id' u).neg.exp.sub_const (1 : ℝ) using 1
    · ext v
      simp [remExp]
    · simp [remExp]
  | succ j ih =>
    convert! ih.sub (((hasDerivAt_id' u).neg.pow (j+1)).div_const
      ((j+1).factorial : ℝ)) using 1
    rw [remExp, Nat.factorial_succ]
    push_cast
    simp only [Pi.neg_apply]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private theorem remExp_continuous (j : ℕ) : Continuous (remExp j) := by
  cases j with
  | zero => exact Real.continuous_exp.comp continuous_id.neg
  | succ j => exact continuous_iff_continuousAt.mpr fun u => (remExp_deriv j u).continuousAt

private theorem remExp_le (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |remExp j u| ≤ u^j / j.factorial := by
  induction j generalizing u with
  | zero =>
    rw [remExp, abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  | succ j ih =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := u) (f' := fun t => -remExp j t) (fun t _ => remExp_deriv j t)
      ((remExp_continuous j).neg.intervalIntegrable _ _)
    rw [remExp_zero, sub_zero] at h
    rw [← Real.norm_eq_abs, ← h]
    have hc : Continuous (fun t : ℝ => t^j / (j.factorial : ℝ)) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t => t^j / (j.factorial : ℝ)) hu
      (Eventually.of_forall fun t ht => by
        rw [norm_neg, Real.norm_eq_abs]
        exact ih ht.1.le) (hc.intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_div]

private def coeff (j : ℕ) : ℂ := (-1 : ℂ)^j / j.factorial

private def scaled (j : ℕ) (a : ℂ) (x z : ℝ) : ℂ :=
  a * (remExp j (z*x) : ℂ) / (z : ℂ)^j

private theorem scaled_le (j : ℕ) (a : ℂ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    ‖scaled j a x z‖ ≤ ‖a * (x : ℂ)^j‖ / (j.factorial : ℝ) := by
  rw [scaled, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hz.le, Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (remExp_le j (mul_nonneg hz.le hx)) (norm_nonneg _)) (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

private theorem scaled_step (j : ℕ) (a : ℂ) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    scaled j a x z = coeff j * (a * (x : ℂ)^j) + (z : ℂ) * scaled (j+1) a x z := by
  unfold scaled coeff
  rw [remExp]
  push_cast
  rw [neg_eq_neg_one_mul ((z : ℂ) * x), mul_pow, mul_pow, pow_succ]
  have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp
  ring

private theorem scaled_limit (j : ℕ) (a : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (scaled j a x) (𝓝[>] 0) (𝓝 (coeff j * (a * (x : ℂ)^j))) := by
  let C := ‖a * (x : ℂ)^(j+1)‖ / ((j+1).factorial : ℝ)
  have hz : Tendsto (fun z : ℝ => z * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (tendsto_id : Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0))).mul_const C
  have ht : Tendsto (fun z : ℝ => (z : ℂ) * scaled (j+1) a x z) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
    exact mul_le_mul_of_nonneg_left (scaled_le _ _ hx hz) hz.le
  have h := ht.const_add (coeff j * (a * (x : ℂ)^j))
  rw [add_zero] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun z hz => (scaled_step j a x hz).symm)

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} {x : E → ℝ} {φ : E → ℂ}
  {B : ℝ} {J : ℕ}

private theorem scaled_int (hx : ∀ v, 0 ≤ x v) (hm : Measurable x)
    (hint : ∀ j ≤ J, Integrable (fun v => φ v * (x v : ℂ)^j) ν)
    {j : ℕ} (hj : j ≤ J) {z : ℝ} (hz : 0 < z) :
    Integrable (fun v => scaled j (φ v) (x v) z) ν := by
  have hφ : AEStronglyMeasurable φ ν := by
    simpa using (hint 0 (Nat.zero_le _)).aestronglyMeasurable
  refine ((hint j hj).norm.div_const (j.factorial : ℝ)).mono' ?_
    (Eventually.of_forall fun v => scaled_le _ _ (hx v) hz)
  have hr : Measurable (fun v => (remExp j (z*x v) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((remExp_continuous j).measurable.comp (measurable_const.mul hm))
  simp only [scaled, div_eq_mul_inv]
  exact (hφ.mul hr.aestronglyMeasurable).mul aestronglyMeasurable_const

private theorem moment_zero (hx : ∀ v, 0 ≤ x v) (hm : Measurable x)
    (hint : ∀ j ≤ J, Integrable (fun v => φ v * (x v : ℂ)^j) ν)
    {j : ℕ} (hj : j ≤ J)
    (hlim : Tendsto (fun z => ∫ v, scaled j (φ v) (x v) z ∂ν) (𝓝[>] 0) (𝓝 0)) :
    (∫ v, φ v * (x v : ℂ)^j ∂ν) = 0 := by
  have hzero := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := ν) (F := fun z v => scaled j (φ v) (x v) z)
    (f := fun v => coeff j * (φ v * (x v : ℂ)^j))
    (fun v => ‖φ v * (x v : ℂ)^j‖ / (j.factorial : ℝ))
    (eventually_mem_nhdsWithin.mono fun z hz =>
      (scaled_int hx hm hint hj hz).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun z hz => Eventually.of_forall fun v =>
      scaled_le _ _ (hx v) hz)
    ((hint j hj).norm.div_const _)
    (Eventually.of_forall fun v => scaled_limit j _ (hx v))
  have he := tendsto_nhds_unique hzero hlim
  rw [integral_const_mul] at he
  have hc : coeff j ≠ 0 := div_ne_zero (pow_ne_zero _ (by simp))
    (by exact_mod_cast j.factorial_ne_zero)
  exact (mul_eq_zero.mp he).resolve_left hc

private theorem scaled_repr (hx : ∀ v, 0 ≤ x v) (hm : Measurable x)
    (hint : ∀ j ≤ J, Integrable (fun v => φ v * (x v : ℂ)^j) ν)
    (hflat : ∀ j : ℕ, Tendsto (fun z : ℝ =>
      (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^j) (𝓝[>] 0) (𝓝 0))
    (j : ℕ) (hj : j ≤ J) :
    (∀ z : ℝ, 0 < z → (∫ v, scaled j (φ v) (x v) z ∂ν) =
        (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^j) ∧
    (∫ v, φ v * (x v : ℂ)^j ∂ν) = 0 := by
  induction j with
  | zero =>
    have h : ∀ z : ℝ, 0 < z → (∫ v, scaled 0 (φ v) (x v) z ∂ν) =
        (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^0 :=
      fun z _ => by simp [scaled, remExp, neg_mul]
    refine ⟨h, ?_⟩
    have hlim := (hflat 0).congr' (eventually_mem_nhdsWithin.mono fun z hz => (h z hz).symm)
    exact moment_zero hx hm hint hj hlim
  | succ j ih =>
    obtain ⟨hprev, hmoment⟩ := ih (Nat.le_of_succ_le hj)
    have h : ∀ z : ℝ, 0 < z → (∫ v, scaled (j+1) (φ v) (x v) z ∂ν) =
        (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^(j+1) := by
      intro z hz
      have he := hprev z hz
      simp_rw [scaled_step j _ _ hz] at he
      rw [integral_add ((hint j (Nat.le_of_succ_le hj)).const_mul _)
        ((scaled_int hx hm hint hj hz).const_mul _), integral_const_mul,
        integral_const_mul, hmoment, mul_zero, zero_add] at he
      have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      rw [pow_succ, ← div_div, ← he, mul_div_cancel_left₀ _ hz']
    refine ⟨h, ?_⟩
    have hlim := (hflat (j+1)).congr' (eventually_mem_nhdsWithin.mono fun z hz => (h z hz).symm)
    exact moment_zero hx hm hint hj hlim

/-- Flatness at zero kills every available moment, including the highest one. -/
theorem laplace_moments (hx : ∀ v, 0 ≤ x v) (hm : Measurable x)
    (hint : ∀ j ≤ J, Integrable (fun v => φ v * (x v : ℂ)^j) ν)
    (hflat : ∀ j : ℕ, Tendsto (fun z : ℝ =>
      (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^j) (𝓝[>] 0) (𝓝 0))
    (j : ℕ) (hj : j ≤ J) :
    (∫ v, φ v * (x v : ℂ)^j ∂ν) = 0 :=
  (scaled_repr hx hm hint hflat j hj).2

/-- The first omitted term controls the flat transform at every positive parameter. -/
theorem laplace_bound (hx : ∀ v, 0 ≤ x v) (hm : Measurable x)
    (hint : ∀ j ≤ J, Integrable (fun v => φ v * (x v : ℂ)^j) ν)
    (hb : ∀ j ≤ J, (∫ v, ‖φ v * (x v : ℂ)^j‖ ∂ν) ≤ B)
    (hflat : ∀ j : ℕ, Tendsto (fun z : ℝ =>
      (∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν) / (z : ℂ)^j) (𝓝[>] 0) (𝓝 0))
    {z : ℝ} (hz : 0 < z) :
    ‖∫ v, φ v * (Real.exp (-z * x v) : ℂ) ∂ν‖ ≤ B * z^J / J.factorial := by
  have h : ‖∫ v, scaled J (φ v) (x v) z ∂ν‖ ≤
      ∫ v, ‖φ v * (x v : ℂ)^J‖ / (J.factorial : ℝ) ∂ν :=
    norm_integral_le_of_norm_le ((hint J le_rfl).norm.div_const _)
      (Eventually.of_forall fun v => scaled_le J _ (hx v) hz)
  rw [(scaled_repr hx hm hint hflat J le_rfl).1 z hz, norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hz.le, integral_div] at h
  have h' := h.trans (div_le_div_of_nonneg_right (hb J le_rfl) (by positivity))
  simpa only [div_mul_eq_mul_div] using (div_le_iff₀ (pow_pos hz J)).mp h'

end FiniteBorsuk.MatrixModel.Gauss
