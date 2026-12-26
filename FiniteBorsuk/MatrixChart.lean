module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hyperbolic coordinates for matrix-valued incidences

We write the middle block as 2Z at every prime. This ranges over the full
module at odd primes and the prescribed even module at 2. All identities
through the chart equality criterion hold over arbitrary commutative rings,
including finite quotients of even characteristic.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixChart

open Matrix

variable {R : Type*} [CommRing R] {b k : ℕ}

abbrev Rect (k b : ℕ) (R : Type*) := Matrix (Fin k) (Fin b) R
abbrev Square (k : ℕ) (R : Type*) := Rect k k R

structure Form (b : ℕ) (R : Type*) [CommRing R] where
  H : Square b R
  symm : Hᵀ = H

def form (D : Form b R) (Z W : Rect k b R) : Square k R := Z * D.H * Wᵀ

@[simp] theorem form_transpose (D : Form b R) (Z W : Rect k b R) :
    (form D Z W)ᵀ = form D W Z := by
  simp only [form, transpose_mul, transpose_transpose, D.symm, Matrix.mul_assoc]

@[ext] structure Coord (D : Form b R) (k : ℕ) where
  Z : Rect k b R
  T : Square k R
  skew : Tᵀ = -T
  diag : ∀ i, T i i = 0

namespace Coord

variable {D : Form b R}

/-- The central coordinate of the group law is alternating, even in characteristic two. -/
def correction (D : Form b R) (Z W : Rect k b R) :=
  (2 : R) • (form D Z W - form D W Z)

instance : Mul (Coord D k) where
  mul g h :=
    { Z := g.Z + h.Z
      T := g.T + h.T - correction D g.Z h.Z
      skew := by
        simp only [correction, transpose_sub, transpose_add, transpose_smul,
          g.skew, h.skew, form_transpose, smul_sub]
        abel
      diag := by
        intro i
        have hdiag := congrArg (fun M : Square k R => M i i)
          (form_transpose D g.Z h.Z)
        change form D g.Z h.Z i i = form D h.Z g.Z i i at hdiag
        simp [correction, g.diag, h.diag, hdiag] }

instance : One (Coord D k) where
  one := ⟨0, 0, by simp, by simp⟩

instance : Inv (Coord D k) where
  inv g := ⟨-g.Z, -g.T, by rw [transpose_neg, g.skew], by simp [g.diag]⟩

@[simp] theorem mul_Z (g h : Coord D k) : (g * h).Z = g.Z + h.Z := rfl
@[simp] theorem mul_T (g h : Coord D k) :
    (g * h).T = g.T + h.T - correction D g.Z h.Z := rfl
@[simp] theorem inv_Z (g : Coord D k) : g⁻¹.Z = -g.Z := rfl
@[simp] theorem inv_T (g : Coord D k) : g⁻¹.T = -g.T := rfl
@[simp] theorem one_Z : (1 : Coord D k).Z = 0 := rfl
@[simp] theorem one_T : (1 : Coord D k).T = 0 := rfl

instance : Group (Coord D k) where
  mul_assoc g h u := by
    apply Coord.ext
    · simp [add_assoc]
    · simp only [mul_T, mul_Z, correction, form, transpose_add, Matrix.add_mul,
        Matrix.mul_add, smul_sub, smul_add]
      abel
  one_mul g := by apply Coord.ext <;> simp [correction, form]
  mul_one g := by apply Coord.ext <;> simp [correction, form]
  inv_mul_cancel g := by apply Coord.ext <;> simp [correction, form]

/-- The third block in the frame (I, 2Z, C). -/
def C (g : Coord D k) := g.T - (2 : R) • form D g.Z g.Z

def chart (g : Coord D k) := ((2 : R) • g.Z, g.C)

/-- The product of the two frames using the hyperbolic Gram matrix. -/
def gram (g h : Coord D k) :=
  g.C + h.Cᵀ + form D ((2 : R) • g.Z) ((2 : R) • h.Z)

theorem difference (g h : Coord D k) : gram g h = (g * h⁻¹).C := by
  simp only [gram, C, transpose_sub, h.skew, transpose_smul, form_transpose]
  simp only [mul_T, inv_T,
    mul_Z, inv_Z, correction, two_smul, form, transpose_add, transpose_neg, Matrix.add_mul,
    Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]
  abel

theorem null (g : Coord D k) : gram g g = 0 := by
  simp [difference, C, form]

theorem chart_eq_iff (g h : Coord D k) :
    chart g = chart h ↔ (2 : R) • g.Z = (2 : R) • h.Z ∧ g.T = h.T := by
  have aux (hz : (2 : R) • g.Z = (2 : R) • h.Z) :
      (2 : R) • form D g.Z g.Z = (2 : R) • form D h.Z h.Z := by
    unfold form
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, hz, Matrix.smul_mul, Matrix.smul_mul,
      ← Matrix.mul_smul, ← transpose_smul, hz, transpose_smul, Matrix.mul_smul]
  rw [chart, chart, Prod.mk.injEq]
  constructor
  · rintro ⟨hz, hc⟩
    rw [C, C, aux hz] at hc
    exact ⟨hz, by simpa using hc⟩
  · rintro ⟨hz, ht⟩
    exact ⟨hz, by rw [C, C, aux hz, ht]⟩

theorem chart_injective [IsDomain R] [NeZero (2 : R)] :
    Function.Injective (chart (D := D) (k := k)) := by
  intro g h he
  obtain ⟨hz, ht⟩ := (chart_eq_iff g h).mp he
  refine Coord.ext ?_ ht
  ext i j
  apply mul_left_cancel₀ (NeZero.ne (2 : R))
  exact congrArg (fun M : Rect k b R => M i j) hz

/-- The terms linear in an additive coordinate increment at V. -/
def firstOrder (V : Rect k b R) (p : Coord D k) :=
  p.T - (2 : R) • (form D p.Z V + form D V p.Z)

theorem expansion (g p : Coord D k) :
    g.T + p.T - (2 : R) • form D (g.Z + p.Z) (g.Z + p.Z) =
      g.C + firstOrder g.Z p - (2 : R) • form D p.Z p.Z := by
  simp only [C, firstOrder, form, Matrix.add_mul, transpose_add, Matrix.mul_add, smul_add]
  abel

theorem firstOrder_four (V : Rect k b R) (U : Rect k b R)
    (hu : U * (D.H * Vᵀ) = 1) (M : Square k R) :
    ∃ p : Coord D k, firstOrder V p = (4 : R) • M := by
  let Z := -(M * U)
  let T := (2 : R) • (M - Mᵀ)
  have hT : Tᵀ = -T := by
    simp only [T, transpose_smul, transpose_sub, transpose_transpose, smul_sub]
    abel
  have hZ : form D Z V = -M := by
    simp [Z, form, Matrix.mul_assoc, hu]
  have hV : form D V Z = -Mᵀ := by
    rw [← form_transpose, hZ, transpose_neg]
  refine ⟨⟨Z, T, hT, by simp [T]⟩, ?_⟩
  change T - (2 : R) • (form D Z V + form D V Z) = _
  rw [hZ, hV, show (4 : R) = 2 + 2 by ring, add_smul]
  simp only [T, two_smul]
  abel

/-- Over the p-adic field the first order map covers the entire matrix space.
The input U is a left inverse of H Vᵀ supplied by the rank of V. -/
theorem firstOrder_surjective {K : Type*} [Field K] [CharZero K]
    {E : Form b K} (V U : Rect k b K) (hu : U * (E.H * Vᵀ) = 1) :
    Function.Surjective (firstOrder V (D := E)) := by
  intro M
  obtain ⟨p, hp⟩ := firstOrder_four V U hu ((4 : K)⁻¹ • M)
  exact ⟨p, by rw [hp, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]⟩

end Coord

section Marginals

variable {G : Type*} [Group G] [Fintype G]

/-- Every nonnegative weight on a finite group difference, including a
condition on closeness, has both uniform marginals up to a common scalar. -/
theorem difference_sums (w : G → R) (g : G) :
    (∑ h, w (g * h⁻¹)) = ∑ h, w h ∧ (∑ h, w (h * g⁻¹)) = ∑ h, w h := by
  constructor
  · exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ (fun _ => rfl)

end Marginals

end FiniteBorsuk.MatrixChart
