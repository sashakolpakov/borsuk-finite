module

public import FiniteBorsuk.MatrixSubmersionBasic
public import Mathlib.Topology.Instances.Matrix

/-!
# Local right inverses of the incidence equations

Choose a right inverse U of X₀. For X nearby, the matrix XU stays
invertible, so U(XU)⁻¹ is a continuous choice of right inverse.
The pivot entries then supply preimages of the standard coordinate
vectors. Their norms stay bounded on a common neighborhood.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open Matrix Filter Topology
open scoped Classical

variable {k ℓ h D : ℕ}

private theorem solve_matrix (X : Mat k ℓ) (hx : X.rank = k) :
    ∃ U : Mat ℓ k, X * U = 1 := by
  have hs : Function.Surjective X.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hx)
  choose u hu using fun a : Fin k => hs ((1 : Mat k k)ᵀ a)
  refine ⟨(Matrix.of u)ᵀ, ?_⟩
  ext i a
  exact congrFun (hu a) i

private theorem pivot_matrix (M : Equations k h) (R : ℝ) (hp : Pivots (realFamily M) D)
    (hD : 0 < D) (hr : 0 < R) (i : Fin h) :
    ∃ P : Mat k k, ∀ j, R⁻¹ * R⁻¹ * (∑ a, ∑ b, realFamily M j a b * P a b) =
      (Pi.single i (1 : ℝ) : Fin h → ℝ) j := by
  obtain ⟨r,s,hrs⟩ := hp i
  refine ⟨Matrix.single r s (R^2 / D), fun j => ?_⟩
  have he : (∑ a, ∑ b, realFamily M j a b * Matrix.single r s (R^2 / D) a b) =
      realFamily M j r s * (R^2 / D) := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · rw [Matrix.single_apply_same]
      · intro b _ hb
        rw [Matrix.single_apply_of_col_ne _ _ hb.symm, mul_zero]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by
        rw [Matrix.single_apply_of_row_ne ha.symm, mul_zero]
    · simp
  rw [he,hrs]
  by_cases hji : j = i
  · subst j
    simp only [↓reduceIte, Pi.single_eq_same]
    field_simp
  · simp [hji]

private theorem solve_basis (M : Equations k h) (R : ℝ) (hp : Pivots (realFamily M) D)
    (hD : 0 < D) (hr : 0 < R) (x₀ : Space k ℓ) (hx : (Coding.matrix x₀).rank = k) :
    ∃ v : Fin h → Space k ℓ → Space k ℓ, (∀ i, ContinuousAt (v i) x₀) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ i, incidentMap M R x (v i x) = Pi.single i (1 : ℝ) := by
  obtain ⟨U,hU⟩ := solve_matrix _ hx
  choose P hP using pivot_matrix M R hp hD hr
  let T (x : Space k ℓ) := Coding.matrix x * U
  have hc : Continuous T := by
    apply continuous_matrix
    intro i j
    simp only [T,Coding.matrix,Matrix.mul_apply,Matrix.of_apply]
    fun_prop
  have hdet : (T x₀).det ≠ 0 := by rw [show T x₀ = 1 from hU, Matrix.det_one]; norm_num
  have hI : ContinuousAt (fun x => (T x)⁻¹) x₀ := by
    have hinv : ContinuousAt Ring.inverse (T x₀).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv _ hinv).comp hc.continuousAt
  let solution (i : Fin h) (A : Mat k k) : Space k ℓ :=
    fun p => (U * A * P i) p.2 p.1
  refine ⟨fun i x => solution i (T x)⁻¹, ?_, ?_⟩
  · intro i
    have hs : Continuous (solution i) := by
      simp only [solution, Matrix.mul_apply]
      fun_prop
    exact hs.continuousAt.comp hI
  · filter_upwards [hc.matrix_det.continuousAt.eventually_ne hdet] with x hdx i
    have he : Coding.matrix x * (Coding.matrix (solution i (T x)⁻¹))ᵀ = P i := by
      change Coding.matrix x * (U * (T x)⁻¹ * P i) = P i
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show Coding.matrix x * U = T x from rfl,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdx), Matrix.one_mul]
    funext j
    rw [incidentMap_scale, he, hP]

/-- Uniformly bounded solutions with the first endpoint fixed nearby. -/
theorem right_inverse (M : Equations k h) (R : ℝ) (hp : Pivots (realFamily M) D)
    (hD : 0 < D) (hr : 0 < R) (x₀ : Space k ℓ) (hx : (Coding.matrix x₀).rank = k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ z : Fin h → ℝ,
      ∃ y, incidentMap M R x y = z ∧ ‖y‖ ≤ C * ‖z‖ := by
  obtain ⟨v,hv,he⟩ := solve_basis M R hp hD hr x₀ hx
  let K (i : Fin h) := ‖v i x₀‖ + 1
  have hK (i : Fin h) : 0 ≤ K i := by unfold K; positivity
  have hb : ∀ᶠ x in 𝓝 x₀, ∀ i, ‖v i x‖ < K i :=
    eventually_all.mpr fun i => (hv i).norm.eventually (gt_mem_nhds (by
      unfold K
      exact lt_add_one _))
  refine ⟨(∑ i, K i) + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hK i)
    zero_lt_one, ?_⟩
  filter_upwards [he,hb] with x hsol hbound z
  refine ⟨∑ i, z i • v i x, ?_, ?_⟩
  · let F : Space k ℓ →ₗ[ℝ] (Fin h → ℝ) :=
      { toFun := incidentMap M R x
        map_add' := incidentMap_add_right M R x
        map_smul' := fun c y => incidentMap_smul_right M R c x y }
    change F (∑ i, z i • v i x) = z
    have hf (i : Fin h) : F (v i x) = Pi.single i (1 : ℝ) := hsol i
    rw [map_sum]
    funext j
    simp [map_smul,hf,Finset.sum_apply,Pi.single_apply]
  · calc
      _ ≤ ∑ i, ‖z i • v i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, K i * ‖z‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul,mul_comm]
        exact mul_le_mul (hbound i).le (norm_le_pi_norm z i) (norm_nonneg _) (hK i)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

/-- Uniformly bounded solutions with the second endpoint fixed nearby. -/
theorem left_inverse (M : Equations k h) (R : ℝ) (hp : Pivots (realFamily M) D)
    (hD : 0 < D) (hr : 0 < R) (x₀ : Space k ℓ) (hx : (Coding.matrix x₀).rank = k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 x₀, ∀ z : Fin h → ℝ,
      ∃ y, incidentMap M R y x = z ∧ ‖y‖ ≤ C * ‖z‖ := by
  have ht : Pivots (realFamily (fun i => (M i)ᵀ)) D := by
    intro i
    obtain ⟨r,s,hs⟩ := hp i
    exact ⟨s,r,hs⟩
  simpa only [incidentMap_transpose] using right_inverse _ R ht hD hr x₀ hx

/-- A product of two small balls about a zero maps into a ball whose
radius is at most a constant times their radius. -/
theorem incidentMap_small (M : Equations k h) (R : ℝ) (x y : Space k ℓ)
    (hz : incidentMap M R x y = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ u ∈ Metric.closedBall x t, ∀ v ∈ Metric.closedBall y t,
        ‖incidentMap M R u v‖ + t ≤ L * t := by
  let H := isCompact_closedBall (0 : Space k ℓ) 1
  obtain ⟨C,hC⟩ := (H.prod (isCompact_closedBall y 1)).exists_bound_of_continuousOn
    (continuous_incidentMap M R).continuousOn
  obtain ⟨D,hD⟩ := ((isCompact_closedBall x 1).prod H).exists_bound_of_continuousOn
    (continuous_incidentMap M R).continuousOn
  refine ⟨|C| + |D| + 1, by positivity, ?_⟩
  intro t ht ht' u hu v hv
  let a := t⁻¹ • (u-x)
  let b := t⁻¹ • (v-y)
  have small (p q : Space k ℓ) (h : p ∈ Metric.closedBall q t) :
      t⁻¹ • (p-q) ∈ Metric.closedBall (0 : Space k ℓ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one,← dist_eq_norm]
    exact h
  have ha : ‖incidentMap M R a v‖ ≤ |C| :=
    (hC (a,v) ⟨small u x hu,Metric.closedBall_subset_closedBall ht' hv⟩).trans (le_abs_self _)
  have hb : ‖incidentMap M R x b‖ ≤ |D| :=
    (hD (x,b) ⟨Metric.mem_closedBall_self zero_le_one, small v y hv⟩).trans (le_abs_self _)
  have he : incidentMap M R u v = t • (incidentMap M R a v + incidentMap M R x b) := by
    have h₁ : t • a + x = u := by unfold a; rw [smul_inv_smul₀ ht.ne',sub_add_cancel]
    have h₂ : t • b + y = v := by unfold b; rw [smul_inv_smul₀ ht.ne',sub_add_cancel]
    conv_lhs => rw [← h₁,incidentMap_add_left,incidentMap_smul_left]
    rw [← h₂,incidentMap_add_right M R x,incidentMap_smul_right,
      hz,add_zero,smul_add]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  calc
    _ ≤ t * (|C| + |D|) + t := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add ha hb)
    _ = _ := by ring

end FiniteBorsuk.MatrixModel.Pivot.Mesh
