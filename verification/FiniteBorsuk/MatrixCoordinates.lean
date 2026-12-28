module

public import FiniteBorsuk.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal coordinates on the span of a matrix family

An orthonormal basis for the Frobenius inner product supplies the
frequencies in the Gaussian bound. Scaling by √r is built into the
linear map. The coefficients of the pairing give the dual coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


open Matrix Module

variable {k ℓ m h r : ℕ}

def vectorize : Mat k k ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k × Fin k) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_vectorize (A : Mat k k) :
    ‖vectorize A‖ ^ 2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

structure Frame (A : Fin m → Mat k k) (r : ℕ) where
  h : ℕ
  bound : h ≤ m
  T : (Fin h → ℝ) →ₗ[ℝ] Mat k k
  mem : ∀ v, T v ∈ Submodule.span ℝ (Set.range A)
  onto : ∀ W ∈ Submodule.span ℝ (Set.range A), ∃ v, T v = W
  size : ∀ v, (∑ i, ∑ j, T v i j ^ 2) = r * ∑ i, v i ^ 2

def frame (A : Fin m → Mat k k) (hr : 0 < r) : Frame A r := by
  let U := Submodule.span ℝ (Set.range A)
  let V := U.map vectorize.toLinearMap
  let e := vectorize.submoduleMap U
  let b := stdOrthonormalBasis ℝ V
  let h := finrank ℝ V
  let L : (Fin h → ℝ) ≃ₗ[ℝ] U :=
    ((WithLp.linearEquiv 2 ℝ (Fin h → ℝ)).symm.trans b.repr.symm.toLinearEquiv).trans e.symm
  let T : (Fin h → ℝ) →ₗ[ℝ] Mat k k := √(r:ℝ) • (U.subtype.comp L.toLinearMap)
  refine ⟨h, ?_, T, fun v => U.smul_mem _ (L v).property, ?_, ?_⟩
  · have hU : finrank ℝ U ≤ m := by
      simpa only [Set.finrank, Fintype.card_fin, U] using (finrank_range_le_card (R := ℝ) A)
    exact (Submodule.finrank_map_le _ _).trans hU
  · intro W hW
    have hp : √(r:ℝ) ≠ 0 := by positivity
    obtain ⟨v, hv⟩ := L.surjective ((√(r:ℝ))⁻¹ • (⟨W,hW⟩ : U))
    refine ⟨v, ?_⟩
    change √(r:ℝ) • (L v : Mat k k) = W
    rw [hv]
    exact smul_inv_smul₀ hp W
  · intro v
    have he : e (L v) = b.repr.symm (WithLp.toLp 2 v) := e.apply_symm_apply _
    have hnorm : ‖vectorize (L v : Mat k k)‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin h))‖ := by
      change ‖e (L v)‖ = _
      rw [he, LinearIsometryEquiv.norm_map]
    rw [← norm_vectorize]
    change ‖vectorize (√(r:ℝ) • (L v : Mat k k))‖ ^ 2 = _
    rw [map_smul, norm_smul, hnorm, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]

variable {A : Fin m → Mat k k}

def Frame.Z (D : Frame A r) (p : Mat k ℓ × Mat k ℓ) (i : Fin D.h) : ℝ :=
  pairing (D.T (Pi.single i 1)) p.1 p.2

theorem Frame.continuous (D : Frame A r) :
    Continuous (D.Z (ℓ := ℓ)) := by
  apply continuous_pi
  intro i
  simp only [Frame.Z, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply]
  fun_prop

theorem Frame.eval (D : Frame A r) (X Y : Mat k ℓ) (v : Fin D.h → ℝ) :
    (∑ i, v i * D.Z (X,Y) i) = pairing (D.T v) X Y := by
  let P : Mat k k →ₗ[ℝ] ℝ :=
    { toFun W := pairing W X Y
      map_add' := fun W Q => by simp [pairing_eq, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c W => by simp [pairing_eq, Finset.mul_sum, mul_assoc] }
  let L := P.comp D.T
  change (∑ i, v i * L (Pi.single i 1)) = L v
  have he : (∑ i, v i • (Pi.single i (1:ℝ) : Fin D.h → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [← smul_eq_mul, ← map_smul]
  rw [← map_sum, he]

theorem Frame.positive (D : Frame A r) (p : Mat k ℓ × Mat k ℓ)
    (hp : ¬ Forbidden A p.1 p.2) : 0 < ∑ i, D.Z p i ^ 2 := by
  by_contra! he
  have hz (i : Fin D.h) : D.Z p i = 0 := by
    have := Finset.single_le_sum (f := fun j => D.Z p j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  apply hp
  rw [forbidden_iff_span]
  intro W hW
  obtain ⟨v, rfl⟩ := D.onto W hW
  rw [← D.eval]
  simp [hz]

theorem Frame.gap (D : Frame A r) {K : Set (Mat k ℓ)} (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, ¬ Forbidden A x y) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K ×ˢ K, a ≤ ∑ i, D.Z p i ^ 2 := by
  by_cases hp : (K ×ˢ K).Nonempty
  · have hc : Continuous (fun p : Mat k ℓ × Mat k ℓ => ∑ i, D.Z p i ^ 2) := by
      have := D.continuous (ℓ := ℓ)
      fun_prop
    obtain ⟨p, h, hm⟩ := (hK.prod hK).exists_isMinOn hp hc.continuousOn
    exact ⟨_, D.positive p (hi _ h.1 _ h.2), fun _ hq => hm hq⟩
  · exact ⟨1,one_pos,fun p h => (hp ⟨p,h⟩).elim⟩

end FiniteBorsuk.MatrixModel.Gauss
