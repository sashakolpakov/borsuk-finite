module

public import FiniteBorsuk.MatrixSignedGram

/-!
# Exact rank of the signed translation tensor

For each pair of blocks and each distinct shift z, select the coordinate
indexed by (i,z) and (j,0). These coordinates give a diagonal principal
submatrix. A diagonal entry counts the representations of z as a sum
of translations from the indicated blocks, and is therefore positive.
-/

@[expose] public noncomputable section
open Finset

namespace FiniteBorsuk.MatrixModel.Signed

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I] {k : ℕ}

private abbrev Index (W : I → Finset G) := Σ i : I, Σ j : I, ↥(shifts W i j)

private def probe (W : I → Finset G) (e : Fin k ≃ I × G) (a : Index W) :=
  (e.symm (a.1,a.2.2.val),e.symm (a.2.1,0))

private lemma feature_probe (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)
    (i j : I) (z : G) (a : Index W) :
    feature σ e i j z (probe W e a) =
      if a.1 = i ∧ a.2.1 = j ∧ a.2.2.val = z then σ.s z 0 else 0 := by
  simp only [probe,feature,atom,Equiv.apply_symm_apply,add_zero,← ite_and,and_assoc]

private lemma probe_orthogonal (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)
    (i j : I) (z : G) (a b : Index W) (hab : a ≠ b) :
    feature σ e i j z (probe W e a) * feature σ e i j z (probe W e b) = 0 := by
  rw [feature_probe,feature_probe]
  split
  · rename_i ha
    split
    · rename_i hb
      exfalso
      obtain ⟨x,y,u⟩ := a
      obtain ⟨x',y',u'⟩ := b
      obtain ⟨rfl,rfl,rfl⟩ := ha
      obtain ⟨rfl,rfl,he⟩ := hb
      have hu : u = u' := Subtype.ext he.symm
      exact hab (by rw [hu])
    · exact mul_zero _
  · exact zero_mul _

variable [Fintype I]

private lemma probe_positive (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)
    (a : Index W) : 0 < gram σ W e (probe W e a) (probe W e a) := by
  have hx := a.2.2.prop
  obtain ⟨⟨v,w⟩,hvw,he⟩ := mem_image.mp hx
  obtain ⟨hv,hw⟩ := mem_product.mp hvw
  change v + w = a.2.2.val at he
  simp only [gram,Matrix.sum_apply,Matrix.vecMulVec_apply]
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ a.1))
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ a.2.1))
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _) hv)
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => mul_self_nonneg _) hw)
  simp [feature_probe,he,σ.unit]

theorem gram_rank_eq (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G) :
    (gram σ W e).rank = ∑ i, ∑ j, (shifts W i j).card := by
  let d (a : Index W) := gram σ W e (probe W e a) (probe W e a)
  have hd (a : Index W) : d a ≠ 0 := (probe_positive σ W e a).ne'
  have hdiag : (gram σ W e).submatrix (probe W e) (probe W e) = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst b
      rw [Matrix.diagonal_apply_eq]
      rfl
    rw [Matrix.diagonal_apply_ne _ hab,Matrix.submatrix_apply]
    simp only [gram,Matrix.sum_apply,Matrix.vecMulVec_apply,
      probe_orthogonal σ W e _ _ _ a b hab,sum_const_zero]
  apply le_antisymm (gram_rank σ W e)
  have h := (gram σ W e).rank_submatrix_le (probe W e) (probe W e)
  rw [hdiag,Matrix.rank_diagonal,Fintype.card_subtype] at h
  rw [filter_true_of_mem (fun a _ => hd a),card_univ] at h
  simpa only [Index,Fintype.card_sigma,Fintype.card_coe] using h

end FiniteBorsuk.MatrixModel.Signed
