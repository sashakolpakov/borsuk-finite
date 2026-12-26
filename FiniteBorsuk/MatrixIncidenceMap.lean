module

public import FiniteBorsuk.MatrixRealInversion

/-!
# Real target coordinates of the incidence map
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k h ℓ : ℕ}

def incidentMap (M : Equations k h) (R : ℝ) (x y : Space k ℓ) : Fin h → ℝ :=
  fun i => pairing (realFamily M i) (Coding.matrix (R⁻¹ • x)) (Coding.matrix (R⁻¹ • y))

theorem incidentMap_dot (M : Equations k h) (R : ℝ) (x y : Space k ℓ) (β : Fin h → ℝ) :
    ∑ i, β i * incidentMap M R x y i =
      pairing (pencil (realFamily M) β) (Coding.matrix (R⁻¹ • x)) (Coding.matrix (R⁻¹ • y)) := by
  simp only [incidentMap, pairing_eq, pencil, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end FiniteBorsuk.MatrixModel.Pivot.Mesh
