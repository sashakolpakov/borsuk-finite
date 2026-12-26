module

public import FiniteBorsuk.MatrixGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The moment order at the prescribed matrix dimensions

The integer J can be taken to be floor(rℓ/16). Its linear size
absorbs both the dimension and the Gaussian normalization cost.
-/

@[expose] public noncomputable section

open Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


structure Orders (h N J : ℕ) : Prop where
  lower : 16 * J ≤ N
  upper : N ≤ 32 * J
  large : 16384 ≤ J
  dimension : 8192 * h ≤ J
  cost : h * log (π * ((J:ℝ) / 32)) ≤ J

theorem orders_of_log {h r ℓ : ℕ} (hh : h ≤ ℓ) (hp : 0 < ℓ)
    (hr : 524288 ≤ r) (hl : log (π * ((r:ℝ) * ℓ)) ≤ (r:ℝ) / 32) :
    Orders h (r*ℓ) (r*ℓ/16) := by
  let J := r*ℓ/16
  have hr' : 524288 * ℓ ≤ r*ℓ := Nat.mul_le_mul_right _ hr
  have hj : 16384 ≤ J := by unfold J; omega
  have hj' : r*ℓ ≤ 32*J := by unfold J; omega
  refine ⟨by omega, hj', hj, ?_, ?_⟩
  · omega
  have hjr : (r:ℝ)*ℓ ≤ 32*J := by exact_mod_cast hj'
  have hju : (J:ℝ) ≤ r*(ℓ:ℝ) := by exact_mod_cast (show J ≤ r*ℓ by unfold J; omega)
  have hjp : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  calc
    _ ≤ (h:ℝ) * ((r:ℝ)/32) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans (Real.log_le_log (by positivity) ?_) hl
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      change (J:ℝ)/32 ≤ _
      linarith
    _ ≤ (ℓ:ℝ) * ((r:ℝ)/32) := by gcongr
    _ ≤ _ := by change _ ≤ (J:ℝ); linarith

theorem eventual_linear {b : ℝ} (hb : 1 < b) (C D : ℝ) :
    ∀ᶠ t : ℕ in atTop, C + D*t ≤ b^t := by
  have h₀ := (tendsto_pow_const_div_const_pow_of_one_lt 0 hb).const_mul C
  have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 hb).const_mul D
  have h := (h₀.add h₁).eventually (gt_mem_nhds (show C*0 + D*0 < 1 by simp))
  filter_upwards [h] with t ht
  change C * ((t:ℝ)^0 / b^t) + D * ((t:ℝ)^1 / b^t) < 1 at ht
  rw [pow_zero, pow_one, ← mul_div_assoc, mul_one, ← mul_div_assoc, ← add_div,
    div_lt_one (pow_pos (by linarith) _)] at ht
  exact ht.le

theorem eventual_orders {q : ℕ} (hq : 1 ≤ q) :
    ∀ᶠ t : ℕ in atTop, ∀ h ≤ cols q t,
      Orders h (svCount q t * cols q t) (svCount q t * cols q t / 16) := by
  let b := svBase q
  let d : ℝ := (q+1:ℕ)
  have hb : 1 < b := svBase_gt hq
  have hb' : 0 < b := zero_lt_one.trans hb
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually
      (eventually_ge_atTop (524288:ℝ)),
    eventual_linear hb (32 * log (π*8)+1) (32 * (log b + 2*log d))] with t ht hl
  intro h hh
  have hr : 524288 ≤ svCount q t := Nat.le_floor ht
  have hc : 0 < cols q t := by unfold cols; positivity
  refine orders_of_log hh hc hr ?_
  have hv : (svCount q t:ℝ) ≤ b^t := Nat.floor_le (by positivity)
  have hu : b^t < (svCount q t:ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : 0 < (svCount q t:ℝ) := by exact_mod_cast (show 0 < svCount q t by omega)
  have he : (cols q t:ℝ) = 8 * d^(2*t) := by unfold cols d; push_cast; rfl
  rw [he]
  calc
    _ ≤ log (π * (b^t * (8 * d^(2*t)))) := Real.log_le_log (by positivity) (by gcongr)
    _ = log (π*8) + (log b + 2*log d)*t := by
      rw [show π * (b^t * (8 * d^(2*t))) = (π*8) * (b^t*d^(2*t)) by ring,
        log_mul (by positivity) (by positivity), log_mul (show b^t ≠ 0 by positivity) (by positivity),
        log_pow, log_pow]
      push_cast
      ring
    _ ≤ _ := by linarith

end FiniteBorsuk.MatrixModel.Gauss
