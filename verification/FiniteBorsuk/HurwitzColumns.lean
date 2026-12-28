module

public import FiniteBorsuk.HurwitzRows

/-!
# Reduction of the column estimate to ordinary residues

The column projection factors through reduction modulo the additive
order q, even at a much finer grid precision. The homomorphism from
this residue group onto the dual of the row image is surjective,
so averaging over its fibers cannot increase the density cost.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace ComplexConjugate

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete

section Columns

variable {G H I : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [Fintype I]

theorem FiberBound.map {f : I → G} {C : ℝ} (hf : FiberBound f C)
    (hC : 0 ≤ C) (π : G →+ H) (hs : Function.Surjective π) :
    FiberBound (π ∘ f) C := by
  intro y
  let g (a : H) : ℝ := if a = y then 1 else 0
  have hg (a) : 0 ≤ g a := by unfold g; split <;> simp
  have hp := MatrixModel.sum_along_hom π g hg
  rw [show univ.image π = univ from by
      ext a
      obtain ⟨x,rfl⟩ := hs a
      exact iff_of_true (mem_image_of_mem _ (mem_univ x)) (mem_univ _),
    card_univ,show (∑ a, g a) = 1 by simp [g],mul_one] at hp
  have ht := hf.test (fun x => g (π x)) (fun _ => hg _)
  simp only [g,sum_boole] at ht hp
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card G:ℝ) by positivity)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,mul_comm (Fintype.card G:ℝ)]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

def column (χ : G →+ AddChar G ℂ) : G →+ AddChar χ.range ℂ where
  toFun x := (AddChar.doubleDualEmb x).compAddMonoidHom χ.range.subtype
  map_zero' := AddChar.ext _ _ fun ψ => ψ.val.map_zero_eq_one
  map_add' x y := AddChar.ext _ _ fun ψ => ψ.val.map_add_eq_mul x y

lemma column_surjective (χ : G →+ AddChar G ℂ) : Function.Surjective (column χ) := by
  intro η
  by_contra hn
  have hz (x : G) : (∑ ψ : χ.range, ψ.val x * η (-ψ)) = 0 := by
    have hne : column χ x ≠ η := fun he => hn ⟨x,he⟩
    have ht := AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    simp only [AddChar.sub_apply] at ht
    exact ht
  have h : (∑ ψ : χ.range, ∑ x, ψ.val x * η (-ψ)) = 0 := by
    rw [sum_comm]
    simp only [hz,sum_const_zero]
  have he (ψ : χ.range) : ψ.val = 0 ↔ ψ = 0 :=
    ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  simp_rw [← sum_mul,AddChar.sum_eq_ite,he] at h
  simp [ite_mul,Fintype.card_ne_zero] at h

end Columns

variable {s : ℕ} {i : Frequency}

abbrev Residue (i : Frequency) := Axis → ZMod (precision i)

instance precision_nonzero (i : Frequency) : NeZero (precision i) := ⟨i.finite.ne'⟩

def modOrder (i : Frequency) (x : Axis → ℤ) : Residue i := fun l => x l

lemma modOrder_surjective (i : Frequency) : Function.Surjective (modOrder i) := by
  intro x
  choose u hu using fun l => ZMod.intCast_surjective (x l)
  exact ⟨u,funext hu⟩

lemma modOrder_add (i : Frequency) (x y : Axis → ℤ) :
    modOrder i (x+y) = modOrder i x + modOrder i y := by
  funext l
  simp [modOrder]

lemma tuple_congruent_order {x y : Axis → ℤ} (he : modOrder i x = modOrder i y) :
    ∃ d, integralTuple x = integralTuple y + (precision i:ℝ) • integralTuple d := by
  choose d hd using fun l => (ZMod.intCast_eq_intCast_iff_dvd_sub (y l) (x l)
    (precision i)).mp (congrFun he.symm l)
  refine ⟨d,?_⟩
  funext j
  unfold integralTuple
  rw [Pi.add_apply,Pi.smul_apply,← map_smul,← map_add]
  congr 1
  ext l
  simp only [Arc.shift_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact_mod_cast sub_eq_iff_eq_add'.mp (hd (j,l))

lemma digitWave_modOrder (h : precision i ≤ s) {x y : Axis → ℤ}
    (he : modOrder i x = modOrder i y) (z : Digits s) :
    digitWave s i z (record s x) = digitWave s i z (record s y) := by
  obtain ⟨a,rfl⟩ := record_surjective s z
  obtain ⟨d,hd⟩ := tuple_congruent_order he
  have hi : (precision i:ℝ) • Arc.α i ∈ L := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,← order_dvd_iff,
      show order (Arc.α i) = precision i from congrArg addOrderOf (frequencies_residue i)]
  rw [digitWave_of_record h,digitWave_of_record h,hd,Chart.form_add_right,
    form_smul_right,phase_add]
  have hp : phase (Arc.α i) ((precision i:ℝ) • Chart.form (integralTuple a) (integralTuple d))
      = 1 := by
    rw [phase,real_inner_smul_right,← real_inner_smul_left]
    exact phase_integral hi (integral_form a d)
  rw [hp,mul_one]

lemma column_modOrder (h : precision i ≤ s) {x y : Axis → ℤ}
    (he : modOrder i x = modOrder i y) :
    column (digitCharacter h) (record s x) = column (digitCharacter h) (record s y) := by
  refine AddChar.ext _ _ fun ψ => ?_
  obtain ⟨a,ha⟩ := (digitCharacter h).rangeRestrict_surjective ψ
  rw [← ha]
  exact digitWave_modOrder h he a

def reduce (i : Frequency) (x : Digits s) := modOrder i (lift s x)

theorem column_factor (h : precision i ≤ s) :
    ∃ π : Residue i →+ AddChar (digitCharacter h).range ℂ,
      Function.Surjective π ∧ ∀ x : Digits s, π (reduce i x) = column (digitCharacter h) x := by
  choose rep hr using modOrder_surjective i
  let F (x : Residue i) := column (digitCharacter h) (record s (rep x))
  have he (x : Axis → ℤ) : F (modOrder i x) = column (digitCharacter h) (record s x) :=
    column_modOrder h (hr _)
  have hadd (x y : Residue i) : F (x+y) = F x + F y := by
    obtain ⟨u,rfl⟩ := modOrder_surjective i x
    obtain ⟨v,rfl⟩ := modOrder_surjective i y
    rw [← modOrder_add,he,he,he,record_add,map_add]
  have hzero : F 0 = 0 := by
    have h₀ := hadd 0 0
    rw [zero_add] at h₀
    exact (add_right_cancel (h₀.symm.trans (zero_add _).symm))
  have hx (x : Digits s) : F (reduce i x) = column (digitCharacter h) x := by
    rw [reduce,he,record_lift]
  refine ⟨⟨⟨F,hzero⟩,hadd⟩,?_,hx⟩
  intro ψ
  obtain ⟨x,rfl⟩ := column_surjective (digitCharacter h) ψ
  exact ⟨reduce i x,hx x⟩

def fullMap (T : Finset (Digits s)) (i : Frequency) (x : ↥T) := reduce i x.val

theorem column_of_full (h : precision i ≤ s) {T : Finset (Digits s)}
    {D : ℝ} (hd : 0 ≤ D) (hf : FiberBound (fullMap T i) D) :
    FiberBound (columnMap T (digitCharacter h)) D := by
  obtain ⟨π,hs,he⟩ := column_factor h
  have heq : columnMap T (digitCharacter h) = π ∘ fullMap T i :=
    funext fun x => (he x.val).symm
  rw [heq]
  exact hf.map hd π hs

namespace Cylinders
variable (A : Cylinders) {P Q : ℝ}

def FullDensity (Q : ℝ) : Prop :=
  ∀ j i, FiberBound (fullMap (A.allowed j (max j (precision i))) i)
    (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i)

def RowDensity (P : ℝ) : Prop :=
  ∀ j i, FiberBound (rowMap (A.allowed j (max j (precision i)))
      (digitCharacter (le_max_right j (precision i))))
    (P * 3^(frequencies.q i).primeFactors.card * (frequencies.c i:ℝ)^2)

theorem uniform_of_row_full (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hr : A.RowDensity P) (hf : A.FullDensity Q) : A.UniformBound (2^20*P*Q) :=
  A.uniform_of_densities hp
    ⟨hr,fun j i => column_of_full _ (by positivity) (hf j i)⟩

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
