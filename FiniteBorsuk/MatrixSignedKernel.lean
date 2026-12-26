module

public import FiniteBorsuk.MatrixSigned

/-!
# The signed translation kernel as a Gram matrix

A contraction of two translated columns forces the shared input to be
w + y. The remaining sign depends only on the two translations. In the
Kronecker product it occurs twice and cancels. Each ordered block pair
therefore contributes rank-one terms indexed by its translation sums.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

open Finset Matrix
open scoped Kronecker

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
    [Fintype G] [Fintype I] {k : ℕ}

/-- Contraction over a common input column of two signed translations. -/
theorem atom_contraction (σ : Sign G) (h : ∀ x : G, x+x = 0) (v w x y : G) :
    ∑ a, atom σ v a x * atom σ w a y =
      σ.s (v+w) w * atom σ (v+w) y x := by
  rw [sum_eq_single (w+y)]
  · have hy : w + (w+y) = y := by rw [← add_assoc, h, zero_add]
    rw [atom, atom, atom, hy, ite_eq_left rfl, ← add_assoc]
    split
    · rw [← σ.add_left, σ.add_right]
    · simp
  · intro a _ ha
    have hn : y ≠ w+a := by
      intro he
      apply ha
      rw [he, ← add_assoc, h, zero_add]
    simp [atom, hn]
  · simp

private theorem contract_pair (σ : Sign G) (h : ∀ x : G, x+x = 0) (v w x y x' y' : G) :
    ∑ a : G × G, (atom σ v a.1 x * atom σ v a.2 x') *
        (atom σ w a.1 y * atom σ w a.2 y') =
      atom σ (v+w) y x * atom σ (v+w) y' x' := by
  calc
    _ = (∑ a, atom σ v a x * atom σ w a y) *
        (∑ a, atom σ v a x' * atom σ w a y') := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [atom_contraction σ h, atom_contraction σ h, mul_mul_mul_comm, σ.unit, one_mul]

omit [Fintype G] in
private theorem gram_entry (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)
    (p q : Fin k × Fin k) :
    gram σ W e p q =
      ∑ v ∈ W (e p.1).1, ∑ w ∈ W (e p.2).1,
        atom σ (v+w) (e p.2).2 (e p.1).2 *
          feature σ e (e p.1).1 (e p.2).1 (v+w) q := by
  simp only [gram, Matrix.sum_apply, vecMulVec_apply]
  rw [sum_eq_single (e p.1).1]
  · rw [sum_eq_single (e p.2).1]
    · simp [feature]
    · intro j _ hj
      simp [feature, Ne.symm hj]
    · simp
  · intro i _ hi
    simp [feature, Ne.symm hi]
  · simp

/-- The matrix of the embedding is the sum of the Gram contributions
from all ordered pairs of blocks, with multiplicities. -/
theorem kernel_eq (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)
    (h : ∀ x : G, x+x = 0) : kernelMatrix (family σ W e) = gram σ W e := by
  ext p q
  rw [gram_entry]
  rw [kernelMatrix, Matrix.sum_apply]
  change (∑ a, family σ W e a p.1 q.1 * family σ W e a p.2 q.2) = _
  simp only [family, Matrix.of_apply]
  by_cases h₁ : (e p.1).1 = (e q.1).1
  · by_cases h₂ : (e p.2).1 = (e q.2).1
    · simp only [feature, h₁.symm, h₂.symm, and_self, ↓reduceIte, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun w _ => contract_pair σ h v w _ _ _ _
    · simp [h₂, Ne.symm h₂, feature]
  · simp [h₁, Ne.symm h₁, feature]

end FiniteBorsuk.MatrixModel.Signed
