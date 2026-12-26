module

public import FiniteBorsuk.MatrixBasis
public import FiniteBorsuk.MatrixSignedRank
public import FiniteBorsuk.MatrixSignedKernel
public import FiniteBorsuk.MatrixSignedSpan
public import FiniteBorsuk.MatrixWords

/-!
# The binary matrix family and integral pivot equations

The kernel properties hold for every binary bilinear form. The
singular-value estimate needed for the Gaussian step concerns a
particular choice of form and is separate from this construction.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed
open Pivot

abbrev Letter (u : ℕ) := Fin u → ZMod 2
abbrev GroupWord (u t : ℕ) := Fin t → Letter u
abbrev BinaryForm (u t : ℕ) := GroupWord u t →+ GroupWord u t →+ ZMod 2

variable {u q t : ℕ} (hq : 2^u = q+1)
include hq in
theorem letter_card : Fintype.card (Letter u) = q+1 := by
  unfold Letter
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hq]

theorem letter_double (x : Letter u) : x+x=0 := by
  funext j
  exact (show ∀ a : ZMod 2, a+a=0 by decide) (x j)

theorem word_double (x : GroupWord u t) : x+x=0 := by
  funext j
  exact letter_double (x j)

def rowIndex (hq : 2^u = q+1) (t : ℕ) : Fin (rows q t) ≃ Block (Letter u) t × GroupWord u t :=
  Fintype.equivOfCardEq (by
    unfold GroupWord
    rw [Fintype.card_fin, Fintype.card_prod, block_card (letter_card hq),
      Fintype.card_fun, Fintype.card_fin, letter_card hq, rows, mul_pow])

def generatorIndex (hq : 2^u = q+1) (t : ℕ) :
    Fin ((q+1)^(2*t)) ≃ GroupWord u t × GroupWord u t :=
  Fintype.equivOfCardEq (by
    unfold GroupWord
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      letter_card hq, Nat.mul_comm 2, pow_mul, sq])

def generators (B : BinaryForm u t) :
    Fin ((q+1)^(2*t)) → Mat (rows q t) (rows q t) :=
  family (signOf B) words (rowIndex hq t) ∘ generatorIndex hq t

variable (B : BinaryForm u t)

theorem kernel_gram :
    kernelMatrix (generators hq B) = gram (signOf B) words (rowIndex hq t) := by
  rw [generators, kernel_reindex, kernel_eq _ _ _ word_double]

theorem kernel_psd : (kernelMatrix (generators hq B)).PosSemidef := by
  rw [kernel_gram]
  exact gram_psd _ _ _

theorem kernel_rank_eq : (kernelMatrix (generators hq B)).rank = rankBase q ^ t := by
  rw [kernel_gram, gram_rank_eq, shifts_card_sum (letter_card hq) letter_double]

theorem kernel_rank : (kernelMatrix (generators hq B)).rank ≤ rankBase q ^ t :=
  (kernel_rank_eq hq B).le

theorem identity_span :
    (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range (generators hq B)) := by
  rw [generators, (generatorIndex hq t).surjective.range_comp]
  exact identity_mem _ _ _ (m := 2^t) (by positivity) words_card

theorem generators_integer (a : Fin ((q+1)^(2*t))) (i j : Fin (rows q t)) :
    ∃ z : ℤ, generators hq B a i j = (z : ℝ) :=
  family_integer _ _ _ _ _ _

/-- A pivot representation of the space of the signed generators. -/
structure Presentation (q t : ℕ) (F : Fin ((q+1)^(2*t)) → Mat (rows q t) (rows q t)) where
  h : ℕ
  positive : 0 < h
  bound : h ≤ (q+1)^(2*t)
  M : Equations (rows q t) h
  D : ℕ
  scale : 0 < D
  pivots : Pivots (realFamily M) D
  span_eq : Submodule.span ℝ (Set.range (realFamily M)) = Submodule.span ℝ (Set.range F)

theorem presentation_exists (hp : 0 < q) :
    Nonempty (Presentation q t (generators hq B)) := by
  have hr : ∀ a i j, ∃ z : ℚ, generators hq B a i j = (z : ℝ) := by
    intro a i j
    obtain ⟨z,hz⟩ := generators_integer hq B a i j
    exact ⟨z,by simpa using hz⟩
  obtain ⟨h,hh,M,D,hD,hpiv,he,hf⟩ := rational_basis (generators hq B) hr
  refine ⟨⟨h,?_,hh,M,D,hD,hpiv,he⟩⟩
  rw [← hf, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]
  intro hb
  have hi := identity_span hq B
  rw [hb, Submodule.mem_bot] at hi
  let i : Fin (rows q t) := ⟨0, by unfold rows; positivity⟩
  have heq := congrArg (fun X : Mat (rows q t) (rows q t) => X i i) hi
  simp at heq

def presentation (hp : 0 < q) : Presentation q t (generators hq B) :=
  Classical.choice (presentation_exists hq B hp)

end FiniteBorsuk.MatrixModel.Signed
