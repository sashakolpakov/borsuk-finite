module

public import FiniteBorsuk.MatrixBasis
public import FiniteBorsuk.MatrixFourier

/-!
# Common-denominator characters of the matrix pencil

The least common denominator makes the numerator vector primitive.
The transpose of the integer pencil therefore satisfies the pivot
criterion of the finite arithmetic Fourier bound, including at composite
moduli where no individual coordinate need be a unit.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {k h q b D : ℕ}

/-- The integer numerator vector at the least common denominator. -/
def numerators (θ : Frequency h) (i : Fin h) : ℤ := (digits θ i).val

theorem numerator_spec (θ : Frequency h) (i : Fin h) :
    (θ i).val * (commonDen θ : ℚ) = (numerators θ i : ℚ) := by
  simpa only [numerators, Int.cast_natCast] using digits_spec θ i

theorem primitive_numerators (θ : Frequency h) :
    primitive (commonDen θ) (numerators θ) := by
  let a (o : Option (Fin h)) := o.elim (commonDen θ : ℤ) (numerators θ)
  let g := univ.gcd a
  have hd (o : Option (Fin h)) : g ∣ a o := gcd_dvd (mem_univ o)
  have hdq : g.natAbs ∣ commonDen θ := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    exact hd none
  obtain ⟨m, hm⟩ := hdq
  have hh := commonDen_pos θ
  rw [hm] at hh
  have hg : 0 < g.natAbs := Nat.pos_of_mul_pos_right hh
  have hp : 0 < m := Nat.pos_of_mul_pos_left hh
  have hr : commonDen θ ∣ m := by
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨u, hu⟩ : (g.natAbs : ℤ) ∣ numerators θ i := Int.natAbs_dvd.mpr (hd (some i))
    have he : (θ i).val = Rat.divInt u m := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by positivity)]
      apply mul_left_cancel₀ (show (g.natAbs : ℚ) ≠ 0 by positivity)
      calc
        _ = (θ i).val * (commonDen θ : ℚ) := by rw [hm, Nat.cast_mul]; ring
        _ = _ := by rw [numerator_spec θ i, hu, Int.cast_mul, Int.cast_natCast]
    rw [he, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  have hle : g.natAbs ≤ 1 := by
    have h := Nat.le_of_dvd hp hr
    rw [hm] at h
    exact Nat.le_of_mul_le_mul_right (by simpa using h : g.natAbs * m ≤ 1 * m) hp
  have hu : IsUnit g := Int.isUnit_iff_natAbs_eq.mpr (le_antisymm hle hg)
  change univ.gcd a = 1
  rw [← Finset.normalize_gcd]
  exact normalize_eq_one.mpr hu

/-- Transposed coefficient matrix. Its action on columns is the one
in the character identity `phase_formula`. -/
def residueMatrix (A : Equations k h) (θ : Frequency h) (q : ℕ) : ModSq k q :=
  Matrix.of fun r s => ∑ i, (numerators θ i : ZMod q) * (A i s r : ZMod q)

theorem residue_pivots {A : Equations k h} (hp : Pivots (realFamily A) D)
    (θ : Frequency h) (q : ℕ) :
    ∃ r s : Fin h → Fin k, ∀ i,
      residueMatrix A θ q (r i) (s i) = (D : ZMod q) * (numerators θ i : ZMod q) := by
  choose r s hrs using hp
  refine ⟨s, r, fun i => ?_⟩
  have h (j : Fin h) : A j (r i) (s i) = if j = i then (D : ℤ) else 0 := by
    have hh := hrs i j
    change (A j (r i) (s i) : ℝ) = _ at hh
    by_cases hj : j = i <;> simp only [hj, ↓reduceIte] at hh ⊢ <;> exact_mod_cast hh
  simp [residueMatrix, h, mul_comm]

variable [NeZero q]

theorem residue_bound {A : Equations k h}
    (hp : Pivots (realFamily A) D) (hD : 0 < D) (θ : Frequency h) (hq : q = commonDen θ)
    (H : ModSq b q) (hH : IsUnit H)
    (u : Columns b k q → ℂ) (w : Columns b k q → ℝ)
    {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ C) :
    (q : ℝ) ^ b * (∑ y, w y * ‖∑ x, (w x : ℂ) * u x *
      matrixPhase (residueMatrix A θ q) H y x‖ ^ 2) ≤
      (D : ℝ) ^ b * (C ^ 2 * (Fintype.card (Columns b k q) : ℝ) ^ 2 *
        ∑ x, w x * ‖u x‖ ^ 2) := by
  obtain ⟨r,s,hrs⟩ := residue_pivots hp θ q
  exact residue_operator_bound _ H hH hD r s (numerators θ)
    (by rw [hq]; exact primitive_numerators θ) hrs u w hw hb

/-- Evaluate a family of integer equations on a matrix of pairings mod q. -/
def test (A : Equations k h) (M : ModSq k q) (i : Fin h) : ZMod q :=
  ∑ r, ∑ s, (A i r s : ZMod q) * M r s

def arithmeticPhase (A : Equations k h) (θ : Frequency h) (M : ModSq k q) : ℂ :=
  AddChar.zmodAddEquiv (1 : ZMod q) (∑ i, (numerators θ i : ZMod q) * test A M i)

theorem phase_add (A : Equations k h) (θ : Frequency h) (M P : ModSq k q) :
    arithmeticPhase A θ (M + P) = arithmeticPhase A θ M * arithmeticPhase A θ P := by
  simp only [arithmeticPhase, test, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

theorem phase_norm (A : Equations k h) (θ : Frequency h) (M : ModSq k q) :
    ‖arithmeticPhase A θ M‖ = 1 := Circle.norm_coe _

theorem phase_columns (A : Equations k h) (θ : Frequency h)
    (H : ModSq b q) (x y : Columns b k q) :
    arithmeticPhase A θ ((Matrix.of x)ᵀ * Hᵀ * Matrix.of y) =
      matrixPhase (residueMatrix A θ q) H x y := by
  rw [phase_formula, arithmeticPhase]
  congr 1
  simp only [residueMatrix, Matrix.of_apply, test, sum_mul, mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [NeZero q] in
private theorem char_sum {ι : Type*} (ψ : AddChar (ZMod q) ℂ) (S : Finset ι)
    (f : ι → ZMod q) : ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

theorem digit_phase (θ : Frequency h) (hq : q = commonDen θ) (i : Fin h) (m : ℤ) :
    AddChar.zmodAddEquiv (1 : ZMod q) ((numerators θ i : ZMod q) * m) =
      Sampling.wave m (θ i).val := by
  rw [← char_mul]
  change ((AddChar.zmod q (numerators θ i) m : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp, Sampling.wave, fourier_coe_apply]
  have hn : (numerators θ i : ℝ) = ((θ i).val : ℝ) * q := by
    rw [hq]
    exact_mod_cast (numerator_spec θ i).symm
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [hn]
  push_cast
  congr 1
  field_simp

variable {n ℓ : ℕ}

/-- Residue matrix of XYᵀ before the real rescaling by N⁻². -/
def Grid.gram (G : Grid k ℓ n) (q : ℕ) (i j : Fin n) : ModSq k q :=
  Matrix.of fun r s => ∑ t, ((G.embed i r t : ℤ) : ZMod q) * ((G.embed j s t : ℤ) : ZMod q)

theorem Grid.phase (G : Grid k ℓ n) (A : Equations k h) (θ : Frequency h)
    (hq : q = commonDen θ) (i j : Fin n) :
    arithmeticPhase A θ (G.gram q i j) =
      ∏ a, Sampling.wave (G.form A i j a) (θ a).val := by
  rw [arithmeticPhase, char_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← digit_phase θ hq]
  simp only [test, Grid.gram, Matrix.of_apply, Grid.form, Int.cast_mul, Int.cast_sum]

private theorem weighted_cs {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) (u v : ι → ℂ) :
    ‖∑ x, (w x : ℂ) * u x * v x‖ ^ 2 ≤
      (∑ x, w x * ‖u x‖ ^ 2) * ∑ x, w x * ‖v x‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x) * ‖u x‖)
    (fun x => Real.sqrt (w x) * ‖v x‖)
  simp only [mul_pow, Real.sq_sqrt (hw _)] at h
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  refine sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x),
    mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _, Real.mul_self_sqrt (hw x), mul_assoc]

/-- Bilinear version for a distribution of density bounded by C
relative to the uniform distribution of all middle blocks. Terms
depending on one input only are allowed in the matrix of pairings. -/
theorem residue_bilinear {A : Equations k h}
    (hp : Pivots (realFamily A) D) (hD : 0 < D) (θ : Frequency h) (hq : q = commonDen θ)
    (H : ModSq b q) (hH : IsUnit H) (L R : Columns b k q → ModSq k q)
    (u v : Columns b k q → ℂ) (w : Columns b k q → ℝ)
    {C : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hb : ∀ x, w x ≤ C / (Fintype.card (Columns b k q) : ℝ)) :
    (q : ℝ) ^ b * ‖∑ x, ∑ y, (w x : ℂ) * w y * u x * v y *
      arithmeticPhase A θ (L x + R y + (Matrix.of x)ᵀ * Hᵀ * Matrix.of y)‖ ^ 2 ≤
      (D : ℝ) ^ b * C ^ 2 * (∑ x, w x * ‖u x‖ ^ 2) * ∑ y, w y * ‖v y‖ ^ 2 := by
  let a (x : Columns b k q) := u x * arithmeticPhase A θ (L x)
  let d (y : Columns b k q) := v y * arithmeticPhase A θ (R y)
  let f (x : Columns b k q) :=
    ∑ y, (w y : ℂ) * d y * matrixPhase (residueMatrix A θ q) H x y
  have he :
      (∑ x, ∑ y, (w x : ℂ) * w y * u x * v y *
        arithmeticPhase A θ (L x + R y + (Matrix.of x)ᵀ * Hᵀ * Matrix.of y)) =
      ∑ x, (w x : ℂ) * a x * f x := by
    simp only [phase_add, phase_columns, f, Finset.mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold a d
    ring
  have op := residue_bound hp hD θ hq H hH d w hw hb
  change (q : ℝ) ^ b * (∑ x, w x * ‖f x‖ ^ 2) ≤ _ at op
  have hcard : (Fintype.card (Columns b k q) : ℝ) ≠ 0 := by positivity
  have hcn : (C / Fintype.card (Columns b k q)) ^ 2 *
      (Fintype.card (Columns b k q) : ℝ) ^ 2 = C ^ 2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hcard]
  rw [hcn] at op
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (weighted_cs w hw a f) (by positivity))
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left op
    (Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg ‖a x‖))))
  simp only [a, d, norm_mul, phase_norm, mul_one]
  apply le_of_eq
  ring

end FiniteBorsuk.MatrixModel.Pivot
