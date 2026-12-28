module

public import FiniteBorsuk.MatrixSigned
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting words and pairwise shifts

A block specifies a nonzero letter at each coordinate. A word either
uses that letter or vanishes there. In a group of exponent two the
sum of two words has two possible letters where the blocks agree,
and four where they differ. All choices can be made independently.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

abbrev Block (α : Type) [Zero α] (t : ℕ) := Fin t → {x : α // x ≠ 0}

section Words

variable {α : Type} [Zero α] [DecidableEq α] {t q : ℕ}

def words (i : Block α t) : Finset (Fin t → α) :=
  Fintype.piFinset fun j => {0,(i j).val}

theorem words_card (i : Block α t) : (words i).card = 2^t := by
  rw [words,Fintype.card_piFinset]
  have he (j : Fin t) : ({0,(i j).val} : Finset α).card = 2 :=
    Finset.card_pair (i j).property.symm
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable [Fintype α]

private theorem letters_card (hc : Fintype.card α = q+1) :
    Fintype.card {x : α // x ≠ 0} = q := by
  change Fintype.card {x : α // ¬x = 0} = _
  rw [Fintype.card_subtype_compl (fun x : α => x = 0),Fintype.card_subtype_eq,hc]
  exact Nat.add_sub_cancel _ _

theorem block_card (hc : Fintype.card α = q+1) (t : ℕ) :
    Fintype.card (Block α t) = q^t := by
  unfold Block
  rw [Fintype.card_fun,Fintype.card_fin,letters_card hc]

end Words

variable {α : Type} [AddCommGroup α] [DecidableEq α] {t q : ℕ}

private def choices (a b : {x : α // x ≠ 0}) : Finset α :=
  {0,a.val,b.val,a.val+b.val}

private theorem choices_iff (a b : {x : α // x ≠ 0}) (z : α) :
    z ∈ choices a b ↔ ∃ x y : α, x ∈ ({0,a.val} : Finset α) ∧
      y ∈ ({0,b.val} : Finset α) ∧ x+y = z := by
  simp only [choices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,0,Or.inl rfl,Or.inl rfl,zero_add _⟩
    · exact ⟨_,0,Or.inr rfl,Or.inl rfl,add_zero _⟩
    · exact ⟨0,_,Or.inl rfl,Or.inr rfl,zero_add _⟩
    · exact ⟨_,_,Or.inr rfl,Or.inr rfl,rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem shifts_eq (i j : Block α t) :
    shifts words i j = Fintype.piFinset (fun k => choices (i k) (j k)) := by
  ext z
  rw [shifts,Finset.mem_image,Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨x,y⟩,hxy,rfl⟩ k
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact (choices_iff _ _ _).mpr ⟨x k,y k,Fintype.mem_piFinset.mp hx k,
      Fintype.mem_piFinset.mp hy k,rfl⟩
  · intro hz
    choose x y hx hy he using fun k => (choices_iff _ _ _).mp (hz k)
    exact ⟨(x,y),Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr hx,Fintype.mem_piFinset.mpr hy⟩,funext he⟩

private theorem choices_card (h : ∀ x : α, x+x = 0) (a b : {x : α // x ≠ 0}) :
    (choices a b).card = if a = b then 2 else 4 := by
  by_cases hab : a = b
  · subst b
    have he : choices a a = {0,a.val} := by
      ext z
      simp [choices,h]
      tauto
    rw [he,Finset.card_pair a.property.symm,ite_eq_left rfl]
  · have hn : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    have hs : a.val+b.val ≠ 0 := fun he => hn (add_right_cancel (he.trans (h b.val).symm))
    have ha : a.val ≠ a.val+b.val := fun he => b.property (add_left_cancel
      ((add_zero a.val).trans he)).symm
    have hb : b.val ≠ a.val+b.val := fun he => a.property (add_right_cancel
      ((zero_add b.val).trans he)).symm
    rw [choices,ite_eq_right hab,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_pair hb]
    · simp [hn,ha]
    · simp [a.property.symm,b.property.symm,hs.symm]

theorem shifts_card (h : ∀ x : α, x+x = 0) (i j : Block α t) :
    (shifts words i j).card = ∏ k, if i k = j k then 2 else 4 := by
  rw [shifts_eq,Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun _ _ => choices_card h _ _

variable [Fintype α]

private theorem choices_sum (hc : Fintype.card α = q+1) (h : ∀ x : α, x+x = 0) :
    (∑ a : {x : α // x ≠ 0}, ∑ b : {x : α // x ≠ 0}, (choices a b).card) = rankBase q := by
  have he (a b : {x : α // x ≠ 0}) :
      (choices a b).card + (if a = b then 2 else 0) = 4 := by
    rw [choices_card h]
    split <;> decide
  have hs := congrArg (fun f : {x : α // x ≠ 0} → {x : α // x ≠ 0} → ℕ =>
    ∑ a, ∑ b, f a b) (funext fun a => funext fun b => he a b)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,letters_card hc,smul_eq_mul] at hs
  apply Eq.symm
  apply Nat.sub_eq_of_eq_add
  rw [mul_comm 2 q,hs]
  ring

/-- The sum is exact, including zero-length blocks and the one-element group. -/
theorem shifts_card_sum (hc : Fintype.card α = q+1) (h : ∀ x : α, x+x = 0) (t : ℕ) :
    (∑ i : Block α t, ∑ j : Block α t, (shifts words i j).card) = rankBase q ^ t := by
  simp_rw [shifts_eq,Fintype.card_piFinset]
  have e (i : Block α t) :
      (∑ j : Block α t, ∏ k, (choices (i k) (j k)).card) =
        ∏ k, ∑ b, (choices (i k) b).card :=
    (Fintype.prod_sum fun k b => (choices (i k) b).card).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (fun _ : Fin t => fun a : {x : α // x ≠ 0} =>
    ∑ b, (choices a b).card)]
  simp [choices_sum hc h]

theorem shifts_bound (hc : Fintype.card α = q+1) (h : ∀ x : α, x+x = 0) (t : ℕ) :
    (∑ i : Block α t, ∑ j : Block α t, (shifts words i j).card) ≤ rankBase q ^ t :=
  (shifts_card_sum hc h t).le

end FiniteBorsuk.MatrixModel.Signed
