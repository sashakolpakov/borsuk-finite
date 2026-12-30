import FiniteBorsuk.HeightInitial

/-! Section 9. Grid and primitivity losses at the precision needed
for the normalized size. No trimming of the original sieve occurs. -/
noncomputable section
open PointCount Selection SieveData MeasureTheory Metric Real
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

private theorem scale_budget {m : ℕ} (h : m ≤ pow10 160000) (hm : 0 < m) :
    10^50*m ≤ N₄₄ ∧ 10^50*m ≤ N₄₄/m := by
  have b : 10^50*m^2 ≤ N₄₄ := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans ?_
    unfold pow10
    rw [← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  refine ⟨(Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) m)).trans b,?_⟩
  rw [Nat.le_div_iff_mul_le hm,mul_assoc,← sq]
  exact b

private theorem precision {m N L : ℕ} (hN : 0 < N)
    (h : 10^50*m ≤ N ∧ 10^50*m ≤ L) :
    2*((m:ℝ)/N) ≤ 2/10^50 ∧ 10^50*(m:ℝ) ≤ L := by
  refine ⟨?_,by exact_mod_cast h.2⟩
  have h1 : 10^50*(m:ℝ) ≤ N := by exact_mod_cast h.1
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h1]

private theorem mesh_precise :
    2*((M:ℝ)/N₄₄) ≤ 2/10^50 ∧ 10^50*(M:ℝ) ≤ ((N₄₄/M:ℕ):ℝ) :=
  precision height_pos (scale_budget Paper.modulus_bound Paper.prefix_modulus_pos)

private theorem normalize {m q N L s n : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hn : 0 < N) (hl : 1 ≤ L)
    (h : 10^50*m ≤ L) (eq : 128*m^2*q = m^9)
    (loss : s-n ≤ (q/m^9 * (3^9/(8*3000^8)) + 3^9/(8*L^8))*N^9) :
    (s-n)*(m/N)^9/q ≤ 3^9/(8*3000^8) + 1/10^45 := by
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hl2 : 10^100*m^2 ≤ L^8 := by
    rw [show (100:ℕ) = 50*2 by decide,pow_mul,← mul_pow]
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
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl2,sq_nonneg m]

private theorem removal_precise :
    (((population N₄₄).card:ℝ) - Paper.n) * unitMass ≤
      3^9/(8*3000^8) + 1/10^45 := by
  rw [unitMass,← mul_div_assoc]
  refine normalize (Nat.cast_pos.mpr Paper.prefix_modulus_pos)
    (Nat.cast_pos.mpr (Nat.pow_pos Paper.prefix_pos)) real_height_pos ?_
    mesh_precise.2 residues_exact (sieve_loss modulus_le)
  exact_mod_cast Nat.div_pos modulus_le Paper.prefix_modulus_pos

theorem exact_volume : V = (511/512) * (32*π^4/945) := by
  have hd : Module.finrank ℝ Space = 9 := by simp [Space]
  rw [shell_volume,measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 4) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one]
  rw [show Nat.doubleFactorial 9 = 945 by decide, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  <;> ring

private theorem combine {v d a b : ℝ}
    (hd : d ≤ 2/10^50) (ha : v - 500*d ≤ a)
    (hb : a-b ≤ 3^9/(8*3000^8) + 1/10^45) (hc : b ≤ v + 500*d) :
    |b-v| ≤ 3^9/(8*3000^8) + 1/10^36 := by
  rw [abs_le]
  constructor <;> linarith

theorem mass_precision :
    |(Paper.n:ℝ)*unitMass - (511/512)*(32*π^4/945)| ≤ 3^9/(8*3000^8) + 1/10^36 := by
  have perm : ∀ x ∈ Paper.A.toFinset, permitted x :=
    fun _ hx => (sieve_member (List.mem_toFinset.mp hx)).1
  have up := full_mass_upper real_height_pos mesh_small Paper.allowed_count perm
    (fun _ hx => (sieve_member (List.mem_toFinset.mp hx)).2)
  rw [List.toFinset_card_of_nodup Paper.nodup,mul_div_assoc] at up
  have loss := removal_precise
  rw [sub_mul] at loss
  rw [← exact_volume]
  exact combine mesh_precise.1 population_mass loss up

end FiniteBorsuk.Height
