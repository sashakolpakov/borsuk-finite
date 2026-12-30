import FiniteBorsuk.HeightCenteredWave
import FiniteBorsuk.HeightSiteCount

/-!
# Exact normalization for the real grid

Every occupancy atom, after averaging over the denominator grid, has
mass 1 / (ρ N⁹). The two actual lists have normalized mass at most 4s⁹.
-/

noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical
namespace FiniteBorsuk.Height.Centered
attribute [local instance] Sieve.vectorEq

theorem rho_pos (i : ℕ) : 0 < rho i := by
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num)
    (pow_pos (Nat.cast_pos.mpr Paper.prefix_modulus_pos) _))
      (pow_pos (pow_pos (Nat.cast_pos.mpr Paper.J_pos) _) _))

set_option maxRecDepth 4096 in
theorem sites_density {i L : ℕ} (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (o : Tags (J^i)) : ((sites L i o).card:ℝ) = rho i * (L:ℝ)^9 := by
  have h : 128*M^2*(J^i)^7 * (sites L i o).card = L^9 := by
    have hh := sites_size hi (Nat.div_pos (Nat.le_of_dvd hL d) Paper.prefix_modulus_pos) o
    rw [Nat.mul_div_cancel' d] at hh
    exact hh
  have e := congrArg (fun n : ℕ => (n:ℝ)) h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  unfold rho
  have p : 0 < 128 * (M:ℝ)^2 * ((J:ℝ)^i)^7 := one_div_pos.mp (rho_pos i)
  rw [← e,one_div,inv_mul_cancel_left₀ p.ne']

theorem sites_mass {i L : ℕ} (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (o : Tags (J^i)) :
    ((sites L i o).card:ℝ) = ((L:ℝ)/N₄₄)^9 * (rho i * (N₄₄:ℝ)^9) := by
  rw [sites_density hi hL d o,div_pow,mul_left_comm,
    div_mul_cancel₀ _ (pow_ne_zero _ real_height_pos.ne')]

private theorem ratio {m p r n : ℝ} (hp : 0 < p) (hr : 0 < r) (hn : 0 < n)
    (e : 2 * (p*r) = m) (a : ℝ) :
    a / (1 / (128*m^2*r^7) * n^9) = a * (m/n)^9 / p^7 := by
  subst m
  field_simp
  <;> ring

theorem nearby_count {C : List Vector9} (h : C.Sublist Paper.A)
    {i : ℕ} (hi : i < 16) (o : Tags (J^i)) (x : Space) :
    ((nearby C i o x).toFinset.card:ℝ) / (rho i * (N₄₄:ℝ)^9) ≤ 4*(s i:ℝ)^9 := by
  have h₀ : 0 < J^i := Nat.pow_pos Paper.J_pos
  have p := Nat.div_pos (Nat.le_of_dvd Paper.prefix_pos (Paper.scale_dvd_half hi.le)) h₀
  have e : 2 * (Paper.halfM / J^i * J^i) = M := by
    rw [Nat.div_mul_cancel (Paper.scale_dvd_half hi.le),Paper.prefix_double]
  have eq : 2 * (((Paper.halfM / J^i:ℕ):ℝ) * ((J:ℝ)^i)) = M := by
    exact_mod_cast e
  have nd := (nearby_sub C i o x).nodup (h.nodup Paper.nodup)
  have ha := nearby_mass h hi o x
  rw [Nat.cast_pow] at ha
  rw [List.toFinset_card_of_nodup nd,rho,
    ratio (Nat.cast_pos.mpr p) (pow_pos (Nat.cast_pos.mpr Paper.J_pos) i) real_height_pos eq]
  exact ha

end FiniteBorsuk.Height.Centered
