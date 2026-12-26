module

public import FiniteBorsuk.MatrixSigned
public import Mathlib.Data.ZMod.Basic

/-!
# Rational generators and the identity in the span

Every bicharacter takes values in {1,-1}. Summing the diagonal
generators counts the words in each block, hence gives the same
positive multiple of the identity on all blocks.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I] {k : ℕ}

def parity (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem parity_add (x y : ZMod 2) : parity (x+y) = parity x * parity y := by
  have h : ∀ a b : ZMod 2, (if a+b = 0 then (1 : ℤ) else -1) =
      (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1) := by decide
  simpa [parity] using congrArg (fun n : ℤ => (n : ℝ)) (h x y)

/-- The sign table from a binary bilinear form. -/
def signOf (B : G →+ G →+ ZMod 2) : Sign G where
  s v a := parity (B v a)
  unit v a := by unfold parity; split <;> norm_num
  add_left v w a := by rw [map_add, AddMonoidHom.add_apply, parity_add]
  add_right v a b := by rw [map_add, parity_add]

variable (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G)

theorem atom_integer (v a x : G) : ∃ n : ℤ, atom σ v a x = (n : ℝ) := by
  unfold atom
  split
  · have h : (σ.s v a - 1) * (σ.s v a + 1) = 0 := by nlinarith [σ.unit v a]
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩
  · exact ⟨0, by simp⟩

theorem family_integer (p : G × G) (x y : Fin k) :
    ∃ n : ℤ, family σ W e p x y = (n : ℝ) := by
  simp only [family,Matrix.of_apply]
  split
  · choose f hf using fun v => atom_integer σ v p.1 (e x).2
    choose g hg using fun v => atom_integer σ v p.2 (e y).2
    use ∑ v ∈ W (e x).1, f v * g v
    simp only [hf, hg, Int.cast_sum, Int.cast_mul]
  · exact ⟨0, by simp⟩

variable [Fintype G]

theorem atom_diagonal (v x y : G) :
    (∑ a, atom σ v a x * atom σ v a y) = if x = y then 1 else 0 := by
  rw [Finset.sum_eq_single (x - v)]
  · simp only [atom,add_sub_cancel,ite_true]
    by_cases h : x = y
    · subst y
      simp [σ.unit]
    · simp [h,Ne.symm h]
  · intro a _ hn
    have h : x ≠ v + a := fun he => hn (by rw [he,add_sub_cancel_left])
    simp [atom,h]
  · simp

theorem family_diagonal {m : ℕ} (h : ∀ i, (W i).card = m) :
    (∑ a, family σ W e (a,a)) = (m : ℝ) • (1 : Mat k k) := by
  ext x y
  rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [family,Matrix.of_apply]
  by_cases hxy : (e x).1 = (e y).1
  · simp only [ite_eq_left hxy]
    rw [Finset.sum_comm]
    have he : (e x).2 = (e y).2 ↔ x = y :=
      ⟨fun he => e.injective (Prod.ext hxy he), fun he => he ▸ rfl⟩
    simp only [atom_diagonal, he, Finset.sum_const, nsmul_eq_mul, h]
  · have hn : x ≠ y := fun he => hxy (he ▸ rfl)
    simp [hxy, hn]

theorem identity_mem {m : ℕ} (hm : 0 < m) (h : ∀ i, (W i).card = m) :
    (1 : Mat k k) ∈ Submodule.span ℝ (Set.range (family σ W e)) := by
  apply ((Submodule.span ℝ (Set.range (family σ W e))).smul_mem_iff
    (show (m : ℝ) ≠ 0 by positivity)).mp
  rw [← family_diagonal σ W e h]
  exact Submodule.sum_mem _ fun a _ => Submodule.subset_span (Set.mem_range_self (a,a))

theorem kernel_reindex {n : ℕ} (b : Fin n ≃ G × G) :
    kernelMatrix (family σ W e ∘ b) = kernelMatrix (family σ W e) := by
  exact Equiv.sum_comp b fun j => Matrix.kroneckerMap (fun x y : ℝ => x * y)
    (family σ W e j) (family σ W e j)

end FiniteBorsuk.MatrixModel.Signed
