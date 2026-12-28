module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Tactic.Positivity

/-!
# The finite Fourier operator in the arithmetic estimate

For a bilinear phase with character map χ, the squared norm of its
averaging operator is at most the reciprocal of the cardinality of the
image of χ. The statement uses sums and clears the denominators.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixModel

open scoped Classical ComplexConjugate
open Finset

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Equal fiber sizes, expressed as the bound for any nonnegative test. -/
theorem sum_along_hom (χ : G →+ H) (f : H → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ((univ.image χ).card : ℝ) * (∑ x, f (χ x)) ≤ (Fintype.card G : ℝ) * ∑ y, f y := by
  have aux (y : H) (hy : y ∈ univ.image χ) :
      ∑ x, f (χ x + y) = ∑ x, f (χ x) := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => by
      simp only [Equiv.coe_addRight, map_add]
  calc
    _ = ∑ _y ∈ univ.image χ, ∑ x, f (χ x) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ univ.image χ, ∑ x, f (χ x + y) := sum_congr rfl fun y hy => (aux y hy).symm
    _ ≤ ∑ y, ∑ x, f (χ x + y) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => hf _)
    _ = ∑ _x : G, ∑ y, f y := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft (χ x)) _ _ fun _ => rfl
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem char_parseval (u : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖∑ x, u x * ψ x‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have h (y : G) (ψ : AddChar G ℂ) :
      u x * ψ x * conj (u y * ψ y) = (u x * conj (u y)) * ψ (x - y) := by
    rw [map_mul, sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
    ring
  simp_rw [h, ← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [mul_comm]

/-- For equal-size input and output groups G, divide by |G|² and by
the image cardinality to obtain the normalized squared L² bound. -/
theorem finite_operator_bound (χ : G →+ AddChar G ℂ) (u : G → ℂ) :
    ((univ.image χ).card : ℝ) * (∑ y, ‖∑ x, u x * χ y x‖ ^ 2) ≤
      (Fintype.card G : ℝ) ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
  have h := sum_along_hom χ (fun ψ => ‖∑ x, u x * ψ x‖ ^ 2) (fun _ => sq_nonneg _)
  rw [char_parseval, ← mul_assoc, ← sq] at h
  exact h


/-- Changing the input and output measure by a density at most C costs
at most C² in the squared operator estimate. -/
theorem finite_weighted_operator_bound (χ : G →+ AddChar G ℂ) (u : G → ℂ)
    (w : G → ℝ) {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ C) :
    ((univ.image χ).card : ℝ) * (∑ y, w y * ‖∑ x, (w x : ℂ) * u x * χ y x‖ ^ 2) ≤
      C ^ 2 * (Fintype.card G : ℝ) ^ 2 * ∑ x, w x * ‖u x‖ ^ 2 := by
  let v (x : G) := (w x : ℂ) * u x
  let f (y : G) := ‖∑ x, v x * χ y x‖ ^ 2
  let N : ℝ := (univ.image χ).card
  have hC : 0 ≤ C := (hw 0).trans (hb 0)
  have hout : (∑ y, w y * f y) ≤ C * ∑ y, f y := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)
  have hin : (∑ x, ‖v x‖ ^ 2) ≤ C * ∑ x, w x * ‖u x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [v, norm_mul, Complex.norm_of_nonneg (hw x), mul_pow]
    rw [← mul_assoc C, sq (w x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb x) (hw x)) (sq_nonneg _)
  calc
    _ ≤ N * (C * ∑ y, f y) := mul_le_mul_of_nonneg_left hout (by positivity)
    _ = C * (N * ∑ y, f y) := by ring
    _ ≤ C * ((Fintype.card G : ℝ) ^ 2 * ∑ x, ‖v x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (finite_operator_bound χ v) hC
    _ ≤ C * ((Fintype.card G : ℝ) ^ 2 * (C * ∑ x, w x * ‖u x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (sq_nonneg _)) hC
    _ = _ := by ring

open Matrix


/-- Each column image is large because its cardinality annihilates all
the matrix entries. An identity giving D as a combination of pivot
entries suffices, even if no fixed pivot is a unit modulo q. -/
theorem pivot_bound {k q D : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin k) (ZMod q))
    (hD : 0 < D) {ι : Type*} [Fintype ι] (r s : ι → Fin k) (c : ι → ZMod q)
    (hp : (D : ZMod q) = ∑ i, c i * A (r i) (s i)) :
    q ≤ D * (univ.image A.mulVecLin).card := by
  let m := Fintype.card (LinearMap.range A.mulVecLin)
  have hcard : (univ.image A.mulVecLin).card = m := by
    rw [← Set.toFinset_range, Set.toFinset_card]
    rfl
  have hz (i : ι) : (m : ZMod q) * A (r i) (s i) = 0 := by
    let v := A.mulVecLin.rangeRestrict (Pi.single (s i) 1)
    have H : m • v = 0 := card_nsmul_eq_zero
    have H' := congrArg (fun w : LinearMap.range A.mulVecLin => w.val (r i)) H
    change m • (A.mulVecLin (Pi.single (s i) 1) (r i)) = 0 at H'
    rw [nsmul_eq_mul, mulVecLin_apply, mulVec_single_one] at H'
    exact H'
  rw [hcard]
  have hm : 0 < m := Fintype.card_pos
  refine Nat.le_of_dvd (Nat.mul_pos hD hm) ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
  rw [Nat.cast_mul, hp, sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_assoc, mul_comm _ (m : ZMod q), hz, mul_zero]

omit [AddCommGroup H] [Fintype H] in
/-- Independent columns give the b-th power of the one-column bound.
The hypothesis on χ is the separation property after removing the
invertible H in the bilinear phase. -/
theorem columns_bound {k q D b : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin k) (ZMod q))
    (hD : 0 < D) {ι : Type*} [Fintype ι] (r s : ι → Fin k) (c : ι → ZMod q)
    (hp : (D : ZMod q) = ∑ i, c i * A (r i) (s i))
    (χ : (Fin b → Fin k → ZMod q) → H)
    (hχ : ∀ x y, χ x = χ y → ∀ j, A.mulVec (x j) = A.mulVec (y j)) :
    q ^ b ≤ D ^ b * (univ.image χ).card := by
  let L := A.mulVecLin
  have hcard : (univ.image A.mulVecLin).card = Fintype.card (LinearMap.range L) := by
    rw [← Set.toFinset_range, Set.toFinset_card]
    rfl
  choose lift hlift using fun z : LinearMap.range L => z.property
  let F (v : Fin b → LinearMap.range L) : ↥(univ.image χ) :=
    ⟨χ (lift ∘ v), mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
  have hinj : Function.Injective F := by
    intro v w h
    have he := hχ (lift ∘ v) (lift ∘ w) (congrArg Subtype.val h)
    funext j
    apply Subtype.ext
    rw [← hlift, ← hlift]
    exact he j
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  have hb := Nat.pow_le_pow_left (pivot_bound A hD r s c hp) b
  rw [mul_pow, hcard] at hb
  exact hb.trans (Nat.mul_le_mul_left _ h)


abbrev Columns (b k q : ℕ) := Fin b → Fin k → ZMod q

/-- Clearing the denominators in the squared norm estimate gives a
q^b factor on the left and a D^b density-adjusted bound on the right. -/
theorem matrix_operator_bound {k q D b : ℕ} [NeZero q] (A : Matrix (Fin k) (Fin k) (ZMod q))
    (hD : 0 < D) {ι : Type*} [Fintype ι] (r s : ι → Fin k) (c : ι → ZMod q)
    (hp : (D : ZMod q) = ∑ i, c i * A (r i) (s i))
    (χ : Columns b k q →+ AddChar (Columns b k q) ℂ)
    (hχ : ∀ x y, χ x = χ y → ∀ j, A.mulVec (x j) = A.mulVec (y j))
    (u : Columns b k q → ℂ) (w : Columns b k q → ℝ)
    {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ C) :
    (q : ℝ) ^ b * (∑ y, w y * ‖∑ x, (w x : ℂ) * u x * χ y x‖ ^ 2) ≤
      (D : ℝ) ^ b * (C ^ 2 * (Fintype.card (Columns b k q) : ℝ) ^ 2 *
        ∑ x, w x * ‖u x‖ ^ 2) := by
  have hz : (q : ℝ) ^ b ≤ (D : ℝ) ^ b * ((univ.image χ).card : ℝ) := by
    exact_mod_cast columns_bound A hD r s c hp χ hχ
  apply le_trans (mul_le_mul_of_nonneg_right hz
    (sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (finite_weighted_operator_bound χ u w hw hb) (by positivity)

section Characters


variable {q k b : ℕ} [NeZero q]

def residuePairing (x : Columns b k q) : AddChar (Columns b k q) ℂ where
  toFun y := ∏ j, ∏ i, AddChar.zmodAddEquiv (x j i) (y j i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by simp only [Pi.add_apply, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem residuePairing_injective :
    Function.Injective (residuePairing (b := b) (k := k) (q := q)) := by
  have eval (x : Columns b k q) (j : Fin b) (i : Fin k) (t : ZMod q) :
      residuePairing x (Pi.single j (Pi.single i t)) = AddChar.zmodAddEquiv (x j i) t := by
    change (∏ a, ∏ d, AddChar.zmodAddEquiv (x a d) ((Pi.single j (Pi.single i t) : Columns b k q) a d)) = _
    rw [prod_eq_single j]
    · rw [Pi.single_eq_same, prod_eq_single i, Pi.single_eq_same]
      · intro d _ hd
        rw [Pi.single_eq_of_ne hd, AddChar.map_zero_eq_one]
      · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · simp
  intro x y h
  funext j i
  apply AddChar.zmodAddEquiv.injective
  apply DFunLike.ext
  intro t
  rw [← eval x j i, ← eval y j i, h]

abbrev ModSq (n q : ℕ) := Matrix (Fin n) (Fin n) (ZMod q)

/-- A is the transpose of the matrix formed with the frequency numerators.
H acts on the column index, with the symmetric Gram matrix of the middle block. -/
def phaseCoefficients (A : ModSq k q) (H : ModSq b q) (x : Columns b k q) : Columns b k q :=
  fun j i => H.mulVec (fun a => A.mulVec (x a) i) j

def matrixPhase (A : ModSq k q) (H : ModSq b q) :
    Columns b k q →+ AddChar (Columns b k q) ℂ where
  toFun x := residuePairing (phaseCoefficients A H x)
  map_zero' := by
    apply DFunLike.ext
    intro y
    change (∏ j, ∏ i, AddChar.zmodAddEquiv (phaseCoefficients A H 0 j i) (y j i)) = 1
    have hz (j : Fin b) (i : Fin k) : phaseCoefficients A H 0 j i = 0 := by
      simp only [phaseCoefficients, Pi.zero_apply, Matrix.mulVec_zero]
      exact congrFun H.mulVec_zero j
    simp only [hz, map_zero, AddChar.zero_apply, prod_const_one]
  map_add' x y := by
    have add (j : Fin b) (i : Fin k) :
        phaseCoefficients A H (x + y) j i =
          phaseCoefficients A H x j i + phaseCoefficients A H y j i := by
      simp only [phaseCoefficients, Pi.add_apply, Matrix.mulVec_add]
      exact congrFun (Matrix.mulVec_add H (fun a => A.mulVec (x a) i)
        (fun a => A.mulVec (y a) i)) j
    apply DFunLike.ext
    intro z
    simp only [residuePairing, AddChar.coe_mk, AddChar.add_apply, add, map_add, prod_mul_distrib]

theorem phase_separates (A : ModSq k q) (H : ModSq b q) (hH : IsUnit H)
    (x y : Columns b k q) (he : matrixPhase A H x = matrixPhase A H y) :
    ∀ j, A.mulVec (x j) = A.mulVec (y j) := by
  have h : phaseCoefficients A H x = phaseCoefficients A H y :=
    residuePairing_injective he
  intro j
  funext i
  have hrows : H.mulVec (fun a => A.mulVec (x a) i) =
      H.mulVec (fun a => A.mulVec (y a) i) := by
    funext a
    exact congrFun (congrFun h a) i
  exact congrFun (Matrix.mulVec_injective_of_isUnit hH hrows) j

theorem char_mul (x y : ZMod q) :
    AddChar.zmodAddEquiv x y = AddChar.zmodAddEquiv (1 : ZMod q) (x * y) := by
  change ((AddChar.zmod q x y : Circle) : ℂ) = ((AddChar.zmod q 1 (x * y) : Circle) : ℂ)
  simp [AddChar.zmod]

omit [NeZero q] in
private theorem char_sum {ι : Type*} (ψ : AddChar (ZMod q) ℂ) (S : Finset ι)
    (f : ι → ZMod q) : ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

theorem phase_formula (A : ModSq k q) (H : ModSq b q) (x y : Columns b k q) :
    matrixPhase A H x y = AddChar.zmodAddEquiv (1 : ZMod q)
      (∑ i, ∑ j, A j i * ((Matrix.of x)ᵀ * Hᵀ * Matrix.of y) i j) := by
  let X := (Matrix.of x)ᵀ
  let Y := Matrix.of y
  have coeff (j : Fin b) (i : Fin k) :
      phaseCoefficients A H x j i = (A * X * Hᵀ) i j := by
    simp only [phaseCoefficients, mulVec, dotProduct, mul_apply, transpose_apply, X, of_apply]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have sum_eq : (∑ j, ∑ i, phaseCoefficients A H x j i * y j i) =
      ∑ i, ∑ j, A j i * (X * Hᵀ * Y) i j := by
    simp_rw [coeff]
    rw [sum_comm]
    change Matrix.trace (A * X * Hᵀ * Y) = _
    rw [Matrix.mul_assoc A X, Matrix.mul_assoc A, Matrix.mul_assoc X, sum_comm]
    rfl
  change (∏ j, ∏ i, AddChar.zmodAddEquiv (phaseCoefficients A H x j i) (y j i)) =
    AddChar.zmodAddEquiv (1 : ZMod q) (∑ i, ∑ j, A j i * (X * Hᵀ * Y) i j)
  rw [← sum_eq, char_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [char_sum]
  exact prod_congr rfl fun i _ => char_mul _ _

/-- A common denominator is reduced if its gcd with all the numerators is one. -/
def primitive {ι : Type*} [Fintype ι] (q : ℕ) (a : ι → ℤ) : Prop :=
  univ.gcd (fun o : Option ι => Option.elim o (q : ℤ) a) = 1

omit [NeZero q] in
theorem primitive_combination {ι : Type*} [Fintype ι] {a : ι → ℤ} (ha : primitive q a) :
    ∃ c : ι → ZMod q, (1 : ZMod q) = ∑ i, c i * ↑(a i) := by
  obtain ⟨u, hu⟩ := univ.gcd_eq_sum_mul (fun o : Option ι => Option.elim o (q : ℤ) a)
  unfold primitive at ha
  rw [ha, Fintype.sum_option] at hu
  change (1 : ℤ) = q * u none + ∑ i, a i * u (some i) at hu
  refine ⟨fun i => ↑(u (some i)), ?_⟩
  have h := congrArg (fun x : ℤ => (x : ZMod q)) hu
  simpa [Int.cast_sum, mul_comm] using h

/-- Concrete matrix-character estimate with the common pivot factor D.
The modulus may be composite. A is the transpose of the coefficient
matrix, so the pivot positions here are the transposed positions. -/
theorem residue_operator_bound {D : ℕ} (A : ModSq k q) (H : ModSq b q) (hH : IsUnit H)
    (hD : 0 < D) {ι : Type*} [Fintype ι] (r s : ι → Fin k) (a : ι → ℤ)
    (ha : primitive q a) (hp : ∀ i, A (r i) (s i) = (D : ZMod q) * ↑(a i))
    (u : Columns b k q → ℂ) (w : Columns b k q → ℝ)
    {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ C) :
    (q : ℝ) ^ b * (∑ y, w y * ‖∑ x, (w x : ℂ) * u x * matrixPhase A H y x‖ ^ 2) ≤
      (D : ℝ) ^ b * (C ^ 2 * (Fintype.card (Columns b k q) : ℝ) ^ 2 *
        ∑ x, w x * ‖u x‖ ^ 2) := by
  obtain ⟨c, hc⟩ := primitive_combination ha
  refine matrix_operator_bound A hD r s c ?_ (matrixPhase A H) (phase_separates A H hH)
    u w hw hb
  calc
    _ = (D : ZMod q) * (∑ i, c i * ↑(a i)) := by rw [← hc, mul_one]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hp, mul_left_comm]

end Characters
end FiniteBorsuk.MatrixModel
