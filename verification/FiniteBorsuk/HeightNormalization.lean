import FiniteBorsuk.HeightPopulation
import FiniteBorsuk.HeightBands

/-!
The numerical losses before the sixteen truncations. All very large
powers of ten are handled via comparisons of exponents.
-/
noncomputable section
open PointCount Selection SieveData
namespace FiniteBorsuk.Height

scoped notation "N₄₄" => Selection.pow10 4000000
scoped notation "T₄₄" => Selection.pow10 680000

private theorem decimal_one (k : ℕ) : 1 ≤ pow10 k := Nat.pow_pos (by decide : 0 < 10)

theorem window_one : 1 ≤ T₄₄ := decimal_one 680000

private theorem decimal_budget {u t a : ℕ} (h : 15+u*2+t ≤ a) :
    10^15 * (pow10 u)^2 * pow10 t ≤ pow10 a := by
  unfold pow10
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem estimate {m u t a : ℕ} (h : m ≤ pow10 u) (ha : 15+u*2+t ≤ a) :
    10^15 * m^2 * pow10 t ≤ pow10 a :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))).trans
    (decimal_budget ha)

theorem budget : 10^15 * M^2 * T₄₄ ≤ N₄₄ :=
  @estimate M 160000 680000 4000000 Paper.modulus_bound (by decide)

private theorem budget_bounds {m N t : ℕ} (hm : 0 < m) (ht : 1 ≤ t)
    (b : 10^15 * m^2 * t ≤ N) :
    m ≤ N ∧ 10^15*m ≤ N/m ∧ 10^15*m*t ≤ N := by
  have hm' := Nat.le_self_pow (by decide : 2 ≠ 0) m
  have h : 10^15*m^2 ≤ N := le_trans (Nat.le_mul_of_pos_right _ ht) b
  refine ⟨hm'.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans h),?_,?_⟩
  · rw [Nat.le_div_iff_mul_le hm,mul_assoc,← sq]
    exact h
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm')) b

theorem modulus_le : M ≤ N₄₄ :=
  (budget_bounds Paper.prefix_modulus_pos window_one budget).1

theorem height_pos : 0 < N₄₄ := Paper.prefix_modulus_pos.trans_le modulus_le

theorem real_height_pos : 0 < (N₄₄:ℝ) := Nat.cast_pos.mpr height_pos

private theorem small_mesh {m t N : ℝ} (hn : 0 < N) (hm : 0 ≤ m) (ht : 1 ≤ t)
    (h : 10^15*m*t ≤ N) :
    2*(m/N) ≤ 1/10^12 ∧ 2*(m/N)*t + 2*(m/N) ≤ 1/10^12 := by
  have a := mul_le_mul_of_nonneg_left ht hm
  constructor <;> field_simp <;> linarith

theorem mesh_budget :
    2*((M:ℝ)/N₄₄) ≤ 1/10^12 ∧
    2*((M:ℝ)/N₄₄)*T₄₄ + 2*((M:ℝ)/N₄₄) ≤ 1/10^12 := by
  apply small_mesh real_height_pos (Nat.cast_nonneg _) (by exact_mod_cast window_one)
  exact_mod_cast (budget_bounds Paper.prefix_modulus_pos window_one budget).2.2

set_option maxRecDepth 4096 in
theorem residues_exact :
    128*(M:ℝ)^2 * ((Paper.halfM^7 : ℕ) : ℝ) = (M:ℝ)^9 := by
  have h := Paper.allowed_density 0
  rw [Paper.allowed_count] at h
  have lift {m q : ℕ} (e : 128*m^2*q = m^9) :
      128*(m:ℝ)^2*(q:ℝ) = (m:ℝ)^9 := by exact_mod_cast e
  exact @lift M (Paper.halfM^7) h

private theorem normalize_loss {m q N L s n : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hn : 0 < N) (hl : 1 ≤ L)
    (h : 10^15*m ≤ L) (eq : 128*m^2*q = m^9)
    (loss : s-n ≤ (q/m^9 * (3^9/(8*3000^8)) + 3^9/(8*L^8))*N^9) :
    (s-n)*(m/N)^9/q ≤ 1/10^10 := by
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hl2 : 10^30*m^2 ≤ L^8 := by
    rw [show (30:ℕ) = 15*2 by decide,pow_mul,← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (pow_le_pow_right₀ hl (by decide : 2 ≤ 8))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right loss (by positivity)) hq.le)
  have identity :
      (q/m^9 * (3^9/(8*3000^8)) + 3^9/(8*L^8))*N^9*(m/N)^9/q =
      3^9/(8*3000^8) + (3^9*128*m^2)/(8*L^8) := by
    rw [add_mul,add_mul,add_div]
    congr 1
    · field_simp
    · have em : m^9 / q = 128*m^2 := (div_eq_iff hq.ne').mpr eq.symm
      rw [mul_assoc (3^9:ℝ) 128,← em,div_pow]
      field_simp
  rw [identity]
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hl2,sq_nonneg m]

def unitMass := ((M:ℝ)/N₄₄)^9 / ((Paper.halfM^7:ℕ):ℝ)

theorem unit_pos : 0 < unitMass := by
  exact div_pos (pow_pos (div_pos (Nat.cast_pos.mpr Paper.prefix_modulus_pos)
    real_height_pos) _) (Nat.cast_pos.mpr (Nat.pow_pos Paper.prefix_pos))

theorem removal_loss : (((population N₄₄).card:ℝ) - Paper.n) * unitMass ≤ 1/10^10 := by
  have hl := (budget_bounds Paper.prefix_modulus_pos window_one budget).2.1
  rw [unitMass,← mul_div_assoc]
  refine normalize_loss (Nat.cast_pos.mpr Paper.prefix_modulus_pos)
    (Nat.cast_pos.mpr (Nat.pow_pos Paper.prefix_pos)) real_height_pos ?_
    ?_ residues_exact (sieve_loss modulus_le)
  · exact_mod_cast Nat.div_pos modulus_le Paper.prefix_modulus_pos
  · exact_mod_cast hl

end FiniteBorsuk.Height
