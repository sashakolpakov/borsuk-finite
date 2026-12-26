module

public import FiniteBorsuk.Hurwitz

/-!
# Quaternionic Dirichlet approximation

A collision of points of a Lipschitz cube, followed by left cancellation in
the Hurwitz order, supplies the reduced pair used in §7 of quaternionic.tex.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open scoped Quaternion

private def coord (x : ℍ) : Fin 4 → ℝ := ![x.re, x.imI, x.imJ, x.imK]

private def part (x : ℍ) : ℍ :=
  ⟨(⌊x.re⌋ : ℤ), (⌊x.imI⌋ : ℤ), (⌊x.imJ⌋ : ℤ), (⌊x.imK⌋ : ℤ)⟩

private lemma part_mem (x : ℍ) : part x ∈ L :=
  ⟨⌊x.re⌋, ⌊x.imI⌋, ⌊x.imJ⌋, ⌊x.imK⌋, rfl⟩

private lemma norm_bound {x : ℍ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |coord x i| ≤ r) : ‖x‖ ≤ 2*r := by
  have hs (i) : (coord x i)^2 ≤ r^2 := sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
  have he : ‖x‖^2 = (coord x 0)^2 + (coord x 1)^2 + (coord x 2)^2 + (coord x 3)^2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rfl
  nlinarith only [he, hs 0, hs 1, hs 2, hs 3, hr, norm_nonneg x]

variable {N : ℕ}

private def box (hn : 0 < N) (r : ℝ) : Fin N :=
  ⟨⌊(N : ℝ) * Int.fract r⌋₊, by
    apply (Nat.floor_lt' (by omega)).mpr
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one r)
      (show (0 : ℝ) < N by exact_mod_cast hn)⟩

private lemma box_bound (hn : 0 < N) {r s : ℝ} (h : box hn r = box hn s) :
    |r-s-((⌊r⌋ : ℤ) - (⌊s⌋ : ℤ) : ℝ)| ≤ 1/N := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hl (x : ℝ) : ((box hn x).val : ℝ) ≤ (N : ℝ) * (x - ⌊x⌋) :=
    Nat.floor_le (mul_nonneg hn'.le (Int.fract_nonneg x))
  have hu (x : ℝ) : (N : ℝ) * (x - ⌊x⌋) < ((box hn x).val : ℝ) + 1 :=
    Nat.lt_floor_add_one ((N : ℝ) * Int.fract x)
  rw [abs_le, ← neg_div]
  constructor
  · rw [div_le_iff₀ hn']
    linarith only [hl r, h ▸ hu r, hu s, h ▸ hl r]
  · rw [le_div_iff₀ hn']
    linarith only [h ▸ hu r, hl s]

private def grid (x : Fin 4 → Fin (N+1)) : ℍ :=
  ⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val⟩

private lemma grid_mem (x : Fin 4 → Fin (N+1)) : grid x ∈ L :=
  ⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val, by ext <;> simp [grid]⟩

private lemma grid_coord (x : Fin 4 → Fin (N+1)) (i : Fin 4) :
    coord (grid x) i = (x i).val := by fin_cases i <;> rfl

private lemma grid_bounds {x y : Fin 4 → Fin (N+1)} (hne : x ≠ y) :
    grid x - grid y ≠ 0 ∧ ‖grid x - grid y‖ ≤ 2*N := by
  constructor
  · intro he
    apply hne
    ext i
    have h := congrArg (fun z => coord z i) (sub_eq_zero.mp he)
    change coord (grid x) i = coord (grid y) i at h
    rw [grid_coord, grid_coord] at h
    exact_mod_cast h
  · apply norm_bound (by positivity)
    intro i
    have he : coord (grid x - grid y) i = coord (grid x) i - coord (grid y) i := by
      fin_cases i <;> rfl
    have hx : ((x i).val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (x i).isLt)
    have hy : ((y i).val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (y i).isLt)
    rw [he, grid_coord, grid_coord, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x i).val,
      Nat.cast_nonneg (α := ℝ) (y i).val]

theorem lipschitz_approximation (θ : ℍ) (hn : 0 < N) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ 0 ∧ ‖a‖ ≤ 2*N ∧ ‖a*θ - b‖ ≤ 2/N := by
  let f (x : Fin 4 → Fin (N+1)) (i : Fin 4) := box hn (coord (grid x * θ) i)
  have hc : Fintype.card (Fin 4 → Fin N) < Fintype.card (Fin 4 → Fin (N+1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  obtain ⟨h₁,h₂⟩ := grid_bounds hne
  refine ⟨grid x - grid y, L.sub_mem (grid_mem x) (grid_mem y),
    part (grid x * θ) - part (grid y * θ), L.sub_mem (part_mem _) (part_mem _), h₁,h₂,?_⟩
  rw [sub_mul, show 2 / (N : ℝ) = 2 * (1 / N) by ring]
  apply norm_bound (by positivity)
  intro i
  have h := box_bound hn (r := coord (grid x * θ) i) (s := coord (grid y * θ) i)
    (congrFun he i)
  fin_cases i <;> exact h

/-- The exact, reduced quaternionic approximant and the size bounds from §7.
The equality is in ℍ, hence also holds modulo the Lipschitz lattice. -/
theorem dirichlet (θ : ℍ) (hn : 0 < N) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ 0 ∧ Reduced a b ∧
      ‖a‖ ≤ 2*N ∧ ‖θ - a⁻¹*b‖ ≤ 2 / (N * ‖a‖) := by
  obtain ⟨a,ha,b,hb,ha₀,hsize,herr⟩ := lipschitz_approximation θ hn
  obtain ⟨d,hd,hd₀,A,hA,B,hB,hA₀,rfl,rfl,h⟩ := reduce_pair (L_le_O ha) (L_le_O hb) ha₀
  refine ⟨A,hA,B,hB,hA₀,h,?_,?_⟩
  · rw [norm_mul] at hsize
    exact (le_mul_of_one_le_left (norm_nonneg _) (norm_ge_one hd hd₀)).trans hsize
  · have hN : (0 : ℝ) < N := by exact_mod_cast hn
    have hpos := norm_pos_iff.mpr hA₀
    rw [mul_assoc, ← mul_sub, norm_mul] at herr
    have h' := (le_mul_of_one_le_left (norm_nonneg _) (norm_ge_one hd hd₀)).trans herr
    have he : ‖A‖ * ‖θ-A⁻¹*B‖ = ‖A*θ-B‖ := by
      rw [← norm_mul, mul_sub, mul_inv_cancel_left₀ hA₀]
    rw [← he, le_div_iff₀ hN] at h'
    rw [le_div_iff₀ (mul_pos hN hpos)]
    linarith

end FiniteBorsuk.Hurwitz
