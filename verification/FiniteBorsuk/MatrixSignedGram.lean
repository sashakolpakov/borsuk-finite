module

public import FiniteBorsuk.MatrixSigned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Positivity and rank of the signed translation tensor

All terms of the tensor are positive semidefinite outer products.
For each pair of blocks a feature depends only on the sum of the two
translations. Repeated sums thus contribute only once to the bound
on the dimension of the column space.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I]
  [Fintype I] {k : ℕ}

theorem gram_psd (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G) :
    (gram σ W e).PosSemidef := by
  unfold gram
  refine Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
    Matrix.posSemidef_sum _ fun v _ => Matrix.posSemidef_sum _ fun w _ => ?_
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (feature σ e i j (v+w))

private lemma col_sum {α : Type} (s : Finset α) (M : α → Tensor k) (p : Fin k × Fin k) :
    (∑ i ∈ s, M i).col p = ∑ i ∈ s, (M i).col p := by
  funext q
  simp [Matrix.col,Matrix.sum_apply]

private lemma col_outer (f : Fin k × Fin k → ℝ) (p : Fin k × Fin k) :
    (Matrix.vecMulVec f f).col p = f p • f := by
  funext q
  exact mul_comm _ _

theorem gram_rank (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G) :
    (gram σ W e).rank ≤ ∑ i, ∑ j, (shifts W i j).card := by
  let A := Σ i : I, Σ j : I, ↥(shifts W i j)
  let f (a : A) := feature σ e a.1 a.2.1 a.2.2.val
  have hcard : Fintype.card A = ∑ i, ∑ j, (shifts W i j).card := by
    simp only [A,Fintype.card_sigma,Fintype.card_coe]
  rw [Matrix.rank_eq_finrank_span_cols,← hcard]
  refine le_trans ?_ (finrank_range_le_card (R := ℝ) f)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  simp only [gram,col_sum,col_outer]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun v hv => Submodule.sum_mem _ fun w hw => ?_
  apply Submodule.smul_mem
  have h : v+w ∈ shifts W i j :=
    Finset.mem_image.mpr ⟨(v,w),Finset.mem_product.mpr ⟨hv,hw⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨i,j,v+w,h⟩,rfl⟩

end FiniteBorsuk.MatrixModel.Signed
