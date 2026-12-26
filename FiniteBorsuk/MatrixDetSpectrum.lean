module

public import FiniteBorsuk.MatrixDetMoments
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The spectral input from a real matrix

Diagonalizing TᵀT and using the determinant identity for AB and BA
expresses det(I + 4TTᵀ) as a product over the ordinary singular values.
The trace identity identifies their sum of squares with the Frobenius
norm squared. Both statements allow zero singular values.
-/

@[expose] public noncomputable section

open Matrix Unitary Finset MeasureTheory

namespace FiniteBorsuk.MatrixModel.Gauss

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma det_conj (u : unitary (Matrix n n ℝ)) (D : Matrix n n ℝ) :
    (conjStarAlgAut ℝ _ u D).det = D.det := by
  rw [conjStarAlgAut_apply,det_mul,det_mul,mul_comm _ D.det,mul_assoc,← det_mul,
    mul_star_self_of_mem u.prop,det_one,mul_one]

private lemma det_shift {A : Matrix n n ℝ} (ha : A.IsHermitian) :
    (1 + (4:ℝ) • A).det = ∏ i, (1 + 4 * ha.eigenvalues₀ i) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) :
    Fin (Fintype.card n) ≃ n)
  let U := conjStarAlgAut ℝ _ ha.eigenvectorUnitary
  have hu : 1 + (4:ℝ) • A = U (1 + (4:ℝ) • diagonal ha.eigenvalues) := by
    rw [map_add,map_one,map_smul]
    exact congrArg (fun X => 1 + (4:ℝ) • X) ha.spectral_theorem
  rw [hu]
  unfold U
  rw [det_conj,← diagonal_one,← diagonal_smul,diagonal_add,det_diagonal]
  exact e.symm.prod_comp (fun i => 1 + 4 * ha.eigenvalues₀ i)

private lemma trace_eigs {A : Matrix n n ℝ} (ha : A.IsHermitian) :
    (∑ i, ha.eigenvalues₀ i) = A.trace := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) :
    Fin (Fintype.card n) ≃ n)
  rw [ha.trace_eq_sum_eigenvalues]
  exact (e.symm.sum_comp ha.eigenvalues₀).symm

private lemma gram_eigs (T : Matrix m n ℝ) (i : Fin (Fintype.card n)) :
    T.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_conjTranspose_mul_self T).eigenvalues₀ i := by
  have he : (T.toEuclideanLin.adjoint ∘ₗ T.toEuclideanLin) = (Tᴴ * T).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact (Matrix.toLpLin_mul 2 2 2 Tᴴ T).symm
  rw [LinearMap.sq_singularValues_fin _ finrank_euclideanSpace]
  unfold Matrix.IsHermitian.eigenvalues₀
  exact eigen_eq _ _ he _ _
where
  eigen_eq (A B : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) (he : A = B)
      (ha : A.IsSymmetric) (hb : B.IsSymmetric) :
      ha.eigenvalues finrank_euclideanSpace i = hb.eigenvalues finrank_euclideanSpace i := by
    subst B
    rfl

/-- The squared singular values in nonincreasing order, including zeros. -/
def svSq (T : Matrix m n ℝ) (i : Fin (Fintype.card n)) : ℝ :=
  T.toEuclideanLin.singularValues i ^ 2

theorem det_gram (T : Matrix m n ℝ) :
    (1 + (4:ℝ) • (T * Tᵀ)).det = ∏ i, (1 + 4 * svSq T i) := by
  rw [← Matrix.smul_mul,Matrix.det_one_add_mul_comm,Matrix.mul_smul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial T,det_shift
      (Matrix.isHermitian_conjTranspose_mul_self T)]
  simp only [svSq,gram_eigs]

theorem sum_svSq (T : Matrix m n ℝ) :
    (∑ i, svSq T i) = ∑ i, ∑ j, (T i j)^2 := by
  simp only [svSq,gram_eigs]
  rw [trace_eigs,Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,sq]
  rw [sum_comm]

variable {r ℓ h J : ℕ} {x : ℝ} {z : ℂ}

/-- The spectral input as the two standard inequalities on the frequency matrix. -/
theorem spectrum_of_matrix (T : Matrix m n ℝ)
    (ht : (∑ i, ∑ j, (T i j)^2) = r*x)
    (hb : 2 * (∑ i ∈ univ.filter (fun i => i.val < r), svSq T i) ≤ r*x)
    (hd : ‖z‖^8 * ((1 + (4:ℝ) • (T * Tᵀ)).det)^ℓ ≤ 1) :
    Spectrum (Fintype.card n) r ℓ x z := by
  rw [det_gram] at hd
  refine ⟨svSq T,fun i => sq_nonneg _,?_,(sum_svSq T).trans ht,hb,hd⟩
  intro i j hij
  exact pow_le_pow_left₀ (T.toEuclideanLin.singularValues_nonneg j)
    (T.toEuclideanLin.singularValues_antitone (show i.val ≤ j.val from hij)) 2

/-- The exact decay exponent, in real powers. -/
theorem Spectrum.norm_le {k : ℕ} (hs : Spectrum k r ℓ x z) (hx : 0 ≤ x) :
    ‖z‖ ≤ (1+x)^(-((r:ℝ)*ℓ/8)) := by
  have hp : 0 < 1+x := by positivity
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show 8 ≠ (0:ℕ) by decide)).mp
  rw [← Real.rpow_mul_natCast hp.le,
    show -((r:ℝ)*ℓ/8) * ((8:ℕ):ℝ) = -((r*ℓ:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg hp.le,Real.rpow_natCast,← one_div,le_div_iff₀ (by positivity)]
  exact hs.decay hx

theorem moment_bounds_of_matrix {φ : (Fin h → ℝ) → ℂ} (T : (Fin h → ℝ) → Matrix m n ℝ)
    (hr : 0 < r) (hJ : 16*J ≤ r*ℓ) (hh : h ≤ J) (hm : Measurable φ)
    (ht : ∀ v, (∑ i, ∑ j, (T v i j)^2) = r * ∑ i, v i ^ 2)
    (hb : ∀ v, 2 * (∑ i ∈ univ.filter (fun i => i.val < r), svSq (T v) i) ≤ r * ∑ i, v i ^ 2)
    (hd : ∀ v, ‖φ v‖^8 * ((1 + (4:ℝ) • (T v * (T v)ᵀ)).det)^ℓ ≤ 1)
    (j : ℕ) (hj : j ≤ J) :
    Integrable (fun v => φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j) volume ∧
      (∫ v, ‖φ v * ((∑ i, v i ^ 2 : ℝ) : ℂ)^j‖) ≤ Real.pi ^ h :=
  moment_bounds hr hJ hh hm
    (fun v => spectrum_of_matrix (T v) (ht v) (hb v) (hd v)) j hj

end FiniteBorsuk.MatrixModel.Gauss
