module

public import FiniteBorsuk.BicliqueVarietyLoci

/-! A fixed splitting of the nine rows into two blocks. On a graph
chart the two column spaces have frames [I; A] and [-Aᵀ; I].
The slope and all coefficients can be recovered by polynomial
expressions and division by one nonzero determinant. -/

@[expose] public noncomputable section

open Matrix Module Submodule
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {m n k r d : ℕ}

def pick (f : Fin n → Fin m) : Mat K m n :=
  Matrix.of fun i j => if i = f j then 1 else 0

@[simp] theorem mul_pick (A : Mat K k m) (f : Fin n → Fin m) (i j) :
    (A * pick (K := K) f) i j = A i (f j) := by
  simp [mul_apply,pick]

/-- The two coordinate inclusions, with the identities needed below. -/
structure Split (K : Type*) [Field K] (r d : ℕ) where
  U : Mat K 9 r
  V : Mat K 9 d
  uu : Uᵀ * U = 1
  vv : Vᵀ * V = 1
  uv : Uᵀ * V = 0
  cover : U * Uᵀ + V * Vᵀ = 1

namespace Split

theorem exists_of_sum (K : Type*) [Field K] (h : r+d = 9) : Nonempty (Split K r d) := by
  let e : Fin r ⊕ Fin d ≃ Fin 9 := Fintype.equivOfCardEq (by simp [h])
  let u := fun i => e (Sum.inl i)
  let v := fun i => e (Sum.inr i)
  refine ⟨pick u,pick v,?_,?_,?_,?_⟩
  · ext i j
    simp only [mul_pick,transpose_apply,one_apply]
    simp only [pick,of_apply,u,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
    by_cases hx : i = j
    · rw [hx,ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hx),ite_eq_right hx]
  · ext i j
    simp only [mul_pick,transpose_apply,one_apply]
    simp only [pick,of_apply,v,Equiv.apply_eq_iff_eq,Sum.inr.injEq]
    by_cases hx : i = j
    · rw [hx,ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hx),ite_eq_right hx]
  · ext i j
    simp only [mul_pick,transpose_apply,Matrix.zero_apply]
    simp [pick,u,v]
  · ext i j
    let f : Fin 9 → K := fun a => (if i = a then 1 else 0) * (if j = a then 1 else 0)
    have eq := e.sum_comp f
    rw [Fintype.sum_sum_type] at eq
    refine eq.trans ?_
    simp [f,one_apply]

variable (S : Split K r d)

theorem vu : S.Vᵀ * S.U = 0 := by
  simpa only [transpose_mul,transpose_transpose,transpose_zero] using
    congrArg Matrix.transpose S.uv

def graph (A : Mat K d r) := S.U + S.V * A

def dual (A : Mat K d r) := S.V - S.U * Aᵀ

theorem head_graph (A : Mat K d r) : S.Uᵀ * S.graph A = 1 := by
  rw [graph, Matrix.mul_add, ← Matrix.mul_assoc, S.uu, S.uv, Matrix.zero_mul, add_zero]

theorem tail_graph (A : Mat K d r) : S.Vᵀ * S.graph A = A := by
  rw [graph, Matrix.mul_add, ← Matrix.mul_assoc, S.vu, S.vv, Matrix.one_mul, zero_add]

theorem tail_dual (A : Mat K d r) : S.Vᵀ * S.dual A = 1 := by
  rw [dual, Matrix.mul_sub, ← Matrix.mul_assoc,S.vv,S.vu,Matrix.zero_mul,sub_zero]

theorem incident_frames (A : Mat K d r) : (S.graph A)ᵀ * S.dual A = 0 := by
  have he := congrArg Matrix.transpose (S.head_graph A)
  have hv := congrArg Matrix.transpose (S.tail_graph A)
  rw [transpose_mul,transpose_transpose,transpose_one] at he
  rw [transpose_mul,transpose_transpose] at hv
  rw [dual, Matrix.mul_sub, ← Matrix.mul_assoc, he,hv,Matrix.one_mul,sub_self]

theorem expand (X : Mat K 9 m) :
    S.U * (S.Uᵀ * X) + S.V * (S.Vᵀ * X) = X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,S.cover,Matrix.one_mul]

theorem dual_of_orthogonal {A : Mat K d r} {Y : Cols K}
    (h : (S.graph A)ᵀ * Y = 0) : S.dual A * (S.Vᵀ * Y) = Y := by
  have he : -(Aᵀ * (S.Vᵀ * Y)) = S.Uᵀ * Y := by
    rw [graph,transpose_add,transpose_mul,Matrix.add_mul,Matrix.mul_assoc] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  rw [dual, Matrix.sub_mul, Matrix.mul_assoc,sub_eq_add_neg,← Matrix.mul_neg,he,add_comm,S.expand]

/-- Pivot columns may be fixed in advance. -/
def pivot (X : Cols K) (E : Mat K 10 r) := S.Uᵀ * (X * E)

def numerator (X : Cols K) (E : Mat K 10 r) :=
  (S.Vᵀ * (X * E)) * (S.pivot X E).adjugate

def slope (X : Cols K) (E : Mat K 10 r) := (S.pivot X E).det⁻¹ • S.numerator X E

theorem slope_mul {X : Cols K} {E : Mat K 10 r} (h : (S.pivot X E).det ≠ 0) :
    S.slope X E * S.pivot X E = S.Vᵀ * (X * E) := by
  rw [slope,numerator,Matrix.smul_mul,Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,
    Matrix.mul_one,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem pivot_factor {X : Cols K} {E : Mat K 10 r} (h : (S.pivot X E).det ≠ 0) :
    S.graph (S.slope X E) * S.pivot X E = X * E := by
  rw [graph,Matrix.add_mul,Matrix.mul_assoc,S.slope_mul h]
  exact S.expand (X * E)

theorem slope_unique {X : Cols K} {E : Mat K 10 r} {A : Mat K d r}
    (h : (S.pivot X E).det ≠ 0) (he : S.graph A * (S.Uᵀ * X) = X) : S.slope X E = A := by
  have ha : A * S.pivot X E = S.Vᵀ * (X * E) := by
    rw [pivot,← Matrix.mul_assoc S.Uᵀ,← Matrix.mul_assoc A]
    conv => lhs; lhs; lhs; rw [← S.tail_graph A]
    rw [Matrix.mul_assoc S.Vᵀ,he,Matrix.mul_assoc]
  calc S.slope X E
    _ = S.slope X E * S.pivot X E * (S.pivot X E)⁻¹ := by
      rw [Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_one]
    _ = A := by
      rw [S.slope_mul h,← ha,Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
        Matrix.mul_one]

theorem pivot_rank {X : Cols K} {E : Mat K 10 r} (h : (S.pivot X E).det ≠ 0) :
    (X * E).rank = r := by
  have hl := rank_mul_le_right S.Uᵀ (X * E)
  rw [show S.Uᵀ * (X * E) = S.pivot X E from rfl,rank_of_det_ne_zero h,Fintype.card_fin] at hl
  exact le_antisymm (rank_le_width _) hl

theorem recover {p : Point K} {E : Mat K 10 r} (hp : p ∈ W K r)
    (h : (S.pivot p.1 E).det ≠ 0) :
    S.graph (S.slope p.1 E) * (S.Uᵀ * p.1) = p.1 ∧
    S.dual (S.slope p.1 E) * (S.Vᵀ * p.2) = p.2 := by
  have he : (p.1 * E).mulVecLin.range = p.1.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · exact hp.2.1.trans (S.pivot_rank h).ge
  obtain ⟨C,hC⟩ := factor_range he.ge
  have hx : S.graph (S.slope p.1 E) * (S.pivot p.1 E * C) = p.1 := by
    rw [← Matrix.mul_assoc,S.pivot_factor h,hC]
  have hg : S.graph (S.slope p.1 E) = (p.1 * E) * (S.pivot p.1 E)⁻¹ := by
    rw [← S.pivot_factor h,Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.mul_one]
  constructor
  · -- Use the head rows of the factorization to determine the coefficient matrix.
    have eq := congrArg (fun Z => S.Uᵀ * Z) hx
    change S.Uᵀ * (S.graph _ * _) = S.Uᵀ * p.1 at eq
    rw [← Matrix.mul_assoc,S.head_graph,Matrix.one_mul] at eq
    rw [eq] at hx
    exact hx
  · apply S.dual_of_orthogonal
    rw [hg,transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,hp.1.2,
      Matrix.mul_zero,Matrix.mul_zero]

end Split
end Biclique.Variety
