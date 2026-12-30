import FiniteBorsuk.HeightDecimalMass
import FiniteBorsuk.HeightPi

/-! The normalizing factor in Section 9. Check only significant
digits of 128 M² by two integer inequalities, then cancel the large
common power of ten symbolically. -/
noncomputable section
open PointCount Selection SieveData Real
namespace FiniteBorsuk.Height

local notation "digitLo" => 452521037801908997688165563914
local notation "digitHi" => 452521037801908997688165563915
local notation "D₄₄" => pow10 35732398

private theorem digits :
    digitLo * pow10 267572 ≤ 128*M^2 ∧ 128*M^2 ≤ digitHi * pow10 267572 := by
  decide +kernel

private theorem power_identity {x a b : ℕ} (h : x*9 = a+b+30) :
    (pow10 x)^9 = pow10 a * pow10 b * 10^30 := by
  unfold pow10
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,h]

private theorem powers : N₄₄^9 = pow10 267572 * D₄₄ * 10^30 :=
  @power_identity 4000000 267572 35732398 (by decide)

private theorem scale {m N q a t : ℕ} (hm : 0 < m) (_hn : 0 < N)
    (hq : 0 < q) (ha : 0 < a) (ht : 0 < t)
    (eq : 128*(m:ℝ)^2*(q:ℝ) = (m:ℝ)^9) (e : N^9 = a*t*10^30)
    (h : digitLo*a ≤ 128*m^2 ∧ 128*m^2 ≤ digitHi*a) :
    ((m:ℝ)/N)^9 / q * t ∈ Set.Icc ((digitLo:ℝ)/10^30) (digitHi/10^30) := by
  have ne : (N:ℝ)^9 = (a:ℝ)*t*10^30 := by exact_mod_cast e
  have id : ((m:ℝ)/N)^9 / q * t = 128*(m:ℝ)^2/(a*10^30) := by
    rw [div_pow,ne,← eq]
    field_simp
  rw [id]
  constructor
  · have lo : (digitLo:ℝ)*a ≤ 128*(m:ℝ)^2 := by exact_mod_cast h.1
    rw [div_le_div_iff₀ (by norm_num) (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right lo (by norm_num)
  · have hi : 128*(m:ℝ)^2 ≤ (digitHi:ℝ)*a := by exact_mod_cast h.2
    rw [div_le_div_iff₀ (by positivity) (by norm_num),← mul_assoc (digitHi:ℝ)]
    exact mul_le_mul_of_nonneg_right hi (by norm_num)

private theorem ten_pos (j : ℕ) : 0 < (pow10 j : ℕ) := Nat.pow_pos (by decide)

theorem scale_bounds : unitMass * D₄₄ ∈ Set.Icc ((digitLo:ℝ)/10^30) (digitHi/10^30) :=
  scale Paper.prefix_modulus_pos height_pos (Nat.pow_pos Paper.prefix_pos)
    (ten_pos _) (ten_pos _) residues_exact powers digits

private theorem decimal {u n t : ℝ} (ht : 0 < t) (hn : 0 ≤ n)
    (hs : u*t ∈ Set.Icc ((digitLo:ℝ)/10^30) (digitHi/10^30))
    (hv : |n*u - (511/512)*(32*π^4/945)| ≤ 3^9/(8*3000^8) + 1/10^36) :
    7.27494685888868408272862 < (1-1/10^40)*n/t ∧
      n/t < 7.27494685888868408272863 := by
  have id : n/t*(u*t) = n*u := by field_simp
  have hp := div_nonneg hn ht.le
  have low := mul_le_mul_of_nonneg_left hs.1 hp
  have high := mul_le_mul_of_nonneg_left hs.2 hp
  rw [id] at low high
  obtain ⟨a,b⟩ := abs_le.mp hv
  rw [mul_div_assoc]
  constructor
  · have pl := pow_le_pow_left₀ (by norm_num) pi_lower.le 4
    linarith only [pl,high,a]
  · have ph := pow_le_pow_left₀ Real.pi_pos.le pi_upper.le 4
    linarith only [ph,low,b]

theorem normalized_size :
    7.27494685888868408272862 < (1-1/10^40)*(Paper.n:ℝ)/D₄₄ ∧
      (Paper.n:ℝ)/D₄₄ < 7.27494685888868408272863 :=
  decimal (Nat.cast_pos.mpr (ten_pos _)) (Nat.cast_nonneg _) scale_bounds mass_precision

end FiniteBorsuk.Height
