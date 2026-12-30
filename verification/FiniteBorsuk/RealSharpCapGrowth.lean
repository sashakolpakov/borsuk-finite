import LeanShadow.CapFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential scale of cap area

For a fixed angle the angular integral has nth-root limit equal to the
sine of that angle. This lets us take the limit in the dimension first
and then increase the angle to π/4, without a uniform asymptotic expansion.
-/

noncomputable section
open MeasureTheory Filter Topology Set Real ShadowVerification.CapFunctions

namespace FiniteBorsuk.RealSharp

def root (n : ℕ) (x : ℝ) : ℝ := x ^ (n : ℝ)⁻¹

theorem root_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    root n x ≤ root n y := Real.rpow_le_rpow hx h (by positivity)

theorem root_pow {n : ℕ} (hn : n ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    root n (a ^ n) = a := by
  unfold root
  rw [← Real.rpow_natCast_mul ha, mul_inv_cancel₀ (by exact_mod_cast hn), Real.rpow_one]

theorem root_const {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => root n C) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_zero, root, Function.comp_def] using (Real.continuousAt_const_rpow hC.ne').tendsto.comp h

theorem root_linear {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => root n (C * n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => root n n) atTop (𝓝 1) := by
    simpa only [root, one_div, Function.comp_def] using
      (tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have e := (root_const hC).mul h
  rw [one_mul] at e
  exact e.congr fun n => (Real.mul_rpow (z := (n:ℝ)⁻¹) hC.le (Nat.cast_nonneg n)).symm

private theorem root_exp_limit {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    Tendsto (fun n : ℕ => root n (C * a ^ (n-2))) atTop (𝓝 a) := by
  have e := (root_const (show 0 < C / a^2 by positivity)).mul_const a
  rw [one_mul] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : C * a ^ (n-2) = C / a^2 * a ^ n := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hn]
  rw [h, root, root, Real.mul_rpow (by positivity) (by positivity)]
  exact congrArg (_ * ·) (root_pow (n := n) (by omega) ha.le).symm

theorem sine_positive {r : ℝ} (hr : 0 < r) (h : r ≤ π/2) : 0 < sin r :=
  sin_pos_of_pos_of_lt_pi hr (by linarith [pi_pos])

theorem cap_positive (m : ℕ) {r : ℝ} (hr : 0 < r) (h : r ≤ π/2) : 0 < capMass m r :=
  mul_pos (normalizer_pos m) (sinPrimitive_pos m _ hr (by linarith [pi_pos]))

theorem cap_le_one (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ π/2) : capMass m r ≤ 1 :=
  ((capMass_strictMono m).monotoneOn ⟨hr,h⟩ ⟨by positivity,le_rfl⟩ h).trans_eq
    (capMass_half_pi m)

private theorem sine_upper (m : ℕ) {r : ℝ} (hr : 0 < r) (h : r ≤ π/2) :
    sinPrimitive m r ≤ r * sin r ^ m := by
  have e : (∫ t in (0:ℝ)..r, sin t ^ m) ≤ ∫ _t in (0:ℝ)..r, sin r ^ m := by
    apply intervalIntegral.integral_mono_on hr.le
      ((continuous_sin.pow m).intervalIntegrable ..) (continuous_const.intervalIntegrable ..)
    intro t ht
    exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos]))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) h ht.2) _
  simpa only [sinPrimitive, intervalIntegral.integral_const, smul_eq_mul, sub_zero] using e

private theorem sine_lower (m : ℕ) {b r : ℝ} (hb : 0 < b) (hr : b < r) (h : r ≤ π/2) :
    (r-b) * sin b ^ m ≤ sinPrimitive m r := by
  have e : (∫ _t in b..r, sin b ^ m) ≤ ∫ t in b..r, sin t ^ m := by
    apply intervalIntegral.integral_mono_on hr.le (continuous_const.intervalIntegrable ..)
      ((continuous_sin.pow m).intervalIntegrable ..)
    intro t ht
    exact pow_le_pow_left₀ (sine_positive hb (hr.le.trans h)).le
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (ht.2.trans h) ht.1) _
  rw [intervalIntegral.integral_const, smul_eq_mul] at e
  have g := sinPrimitive_pos m b hb (by linarith [pi_pos])
  unfold sinPrimitive at *
  have hi : Continuous (fun t => sin t ^ m) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable 0 b) (hi.intervalIntegrable b r)]
  exact e.trans (le_add_of_nonneg_left g.le)

theorem close_below {r : ℝ} (hr : 0 < r) {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 r, P x) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧ P b := by
  have g : ∀ᶠ x in 𝓝[<] r, x < r := self_mem_nhdsWithin
  exact (((lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (g.and (h.filter_mono nhdsWithin_le_nhds))).exists

theorem sine_integral_limit {r : ℝ} (hr : 0 < r) (h : r ≤ π/2) :
    Tendsto (fun n : ℕ => root n (sinPrimitive (n-2) r)) atTop (𝓝 (sin r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hbr,he⟩ := close_below hr
      (continuous_sin.continuousAt.eventually (lt_mem_nhds ha))
    have hp := sine_positive hb (hbr.le.trans h)
    filter_upwards [(root_exp_limit (sub_pos.mpr hbr) hp).eventually (lt_mem_nhds he)] with n hn
    exact lt_of_lt_of_le hn (root_mono n (mul_nonneg (sub_nonneg.mpr hbr.le) (pow_nonneg hp.le _))
      (sine_lower _ hb hbr h))
  · intro a ha
    filter_upwards [(root_exp_limit hr (sine_positive hr h)).eventually (gt_mem_nhds ha)] with n hn
    exact lt_of_le_of_lt (root_mono n (sinPrimitive_pos _ _ hr (by linarith [pi_pos])).le
      (sine_upper _ hr h)) hn

theorem cap_limit {r : ℝ} (hr : 0 < r) (h : r ≤ π/2) :
    Tendsto (fun n : ℕ => root n (capMass (n-2) r)) atTop (𝓝 (sin r)) := by
  have e := (sine_integral_limit hr h).div
    (sine_integral_limit (r := π/2) (by positivity) le_rfl) (by simp)
  rw [sin_pi_div_two, div_one] at e
  apply e.congr
  intro n
  change root n (sinPrimitive (n-2) r) / root n (sinPrimitive (n-2) (π/2)) =
    root n (capMass (n-2) r)
  rw [capMass,normalizer,← div_eq_inv_mul]
  exact (Real.div_rpow (sinPrimitive_pos (n-2) r hr (by linarith [pi_pos])).le
    (sinPrimitive_pos (n-2) (π/2) (by positivity) (by linarith [pi_pos])).le (n:ℝ)⁻¹).symm

theorem cover_budget_limit {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (h : r ≤ π/2) :
    Tendsto (fun n : ℕ => root n (C * n / capMass (n-2) r)) atTop (𝓝 (sin r)⁻¹) := by
  have e := (root_linear hC).div (cap_limit hr h) (sine_positive hr h).ne'
  rw [one_div] at e
  exact e.congr fun n => (Real.div_rpow (mul_nonneg hC.le (Nat.cast_nonneg n))
    (cap_positive (n-2) hr h).le (n : ℝ)⁻¹).symm

end FiniteBorsuk.RealSharp
