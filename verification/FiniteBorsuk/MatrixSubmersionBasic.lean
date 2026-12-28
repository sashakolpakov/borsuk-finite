module

public import FiniteBorsuk.MatrixIncidenceMap

/-!
# Bilinearity and continuity of the rescaled incidence equations
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open Matrix

variable {k h ℓ : ℕ} (M : Equations k h) (R : ℝ)

theorem continuous_incidentMap :
    Continuous (Function.uncurry (incidentMap (ℓ := ℓ) M R)) := by
  change Continuous (fun p : Space k ℓ × Space k ℓ => fun i => incidentMap M R p.1 p.2 i)
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply,
    transpose_apply, Matrix.of_apply]
  fun_prop

theorem incidentMap_add_left (x y z : Space k ℓ) :
    incidentMap M R (x + y) z = incidentMap M R x z + incidentMap M R y z := by
  funext i
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem incidentMap_add_right (x y z : Space k ℓ) :
    incidentMap M R x (y + z) = incidentMap M R x y + incidentMap M R x z := by
  funext i
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]

theorem incidentMap_smul_left (c : ℝ) (x y : Space k ℓ) :
    incidentMap M R (c • x) y = c • incidentMap M R x y := by
  funext i
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem incidentMap_smul_right (c : ℝ) (x y : Space k ℓ) :
    incidentMap M R x (c • y) = c • incidentMap M R x y := by
  funext i
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem incidentMap_transpose (x y : Space k ℓ) :
    incidentMap (fun i => (M i)ᵀ) R x y = incidentMap M R y x := by
  funext i
  rw [incidentMap,incidentMap,pairing_eq,pairing_eq,Finset.sum_comm]
  simp only [realFamily, Matrix.of_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * ·) <| Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem incidentMap_scale (x y : Space k ℓ) (i : Fin h) :
    incidentMap M R x y i =
      R⁻¹ * R⁻¹ * ∑ a, ∑ b, realFamily M i a b * (Coding.matrix x * (Coding.matrix y)ᵀ) a b := by
  simp only [incidentMap, pairing_eq, Coding.matrix, Matrix.mul_apply, transpose_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end FiniteBorsuk.MatrixModel.Pivot.Mesh
