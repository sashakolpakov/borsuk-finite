module

public import FiniteBorsuk.HurwitzOrderCounts
public import FiniteBorsuk.HurwitzChartSum

/-!
# Restricting a row to a thin subset of the ambient residue space

An ambient fiber density bound loses a factor equal to the order
of the character. The fraction of valid points in each row recovers
this loss, up to a factor controlled by the content.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Lattice

open Finset
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace

attribute [local instance] Chart.Local.primeFact residueTopology residueDiscrete

theorem FiberBound.restrict_rows {G H I : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [Fintype I] {f : I → G} {C r n : ℝ}
    (hf : FiberBound f (C*n)) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (π : G →+ H) (hs : Function.Surjective π)
    (good : G → Prop) [DecidablePred good] (hg : ∀ x, good (f x))
    (hc : ∀ y, let T := univ.filter (fun x => π x = y)
               n * (T.filter good).card ≤ r * T.card) :
    FiberBound (π ∘ f) (C*r) := by
  intro y
  let T := univ.filter (fun x => π x = y)
  let W := T.filter good
  have hi : (Fintype.card G : ℝ) * (univ.filter (fun x => (π ∘ f) x = y)).card ≤
      C * n * Fintype.card I * W.card := by
    have h := hf.test (fun x => if x ∈ W then 1 else 0) (by intro; split <;> simp)
    have he (x : I) : f x ∈ W ↔ (π ∘ f) x = y := by simp [W,T,hg]
    simpa only [he, sum_boole, filter_mem_eq_inter, univ_inter] using h
  have ht : (Fintype.card H : ℝ) * T.card ≤ Fintype.card G := by
    let g (a : H) : ℝ := if a = y then 1 else 0
    have hp := MatrixModel.sum_along_hom π g (by intro; unfold g; split <;> simp)
    rw [show univ.image π = univ from by
      ext a
      obtain ⟨x,rfl⟩ := hs a
      exact iff_of_true (mem_image_of_mem _ (mem_univ x)) (mem_univ _),
      card_univ, show (∑ a, g a) = 1 by simp [g], mul_one] at hp
    simpa only [T,g,sum_boole] using hp
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card G:ℝ) by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  calc
    _ = C * Fintype.card I * Fintype.card H * (n * W.card) := by ring
    _ ≤ C * Fintype.card I * Fintype.card H * (r * T.card) :=
      mul_le_mul_of_nonneg_left (hc y) (by positivity)
    _ = C * r * Fintype.card I * (Fintype.card H * (T.card:ℝ)) := by ring
    _ ≤ C * r * Fintype.card I * Fintype.card G :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

variable {i : Frequency} {s : ℕ}

theorem row_modOrder (h : precision i ≤ s) {x y : Axis → ℤ} (he : modOrder i x = modOrder i y) :
    (digitCharacter h).rangeRestrict (record s x) =
      (digitCharacter h).rangeRestrict (record s y) := by
  apply Subtype.ext
  refine AddChar.ext _ _ fun z => ?_
  obtain ⟨a,rfl⟩ := record_surjective s z
  obtain ⟨d,hd⟩ := tuple_congruent_order he
  have hi : (precision i:ℝ) • Arc.α i ∈ L := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,← order_dvd_iff,
      show order (Arc.α i) = precision i from congrArg addOrderOf (frequencies_residue i)]
  change digitWave s i (record s x) (record s a) = digitWave s i (record s y) (record s a)
  rw [digitWave_of_record h,digitWave_of_record h,hd,Chart.form_add_left,
    form_smul_left,phase_add]
  have hp : phase (Arc.α i) ((precision i:ℝ) • Chart.form (integralTuple d) (integralTuple a))
      = 1 := by
    rw [phase,real_inner_smul_right,← real_inner_smul_left]
    exact phase_integral hi (integral_form d a)
  rw [hp,mul_one]

theorem row_factor (h : precision i ≤ s) :
    ∃ π : Residue i →+ (digitCharacter h).range,
      Function.Surjective π ∧ ∀ x : Digits s,
        π (reduce i x) = (digitCharacter h).rangeRestrict x := by
  choose rep hr using modOrder_surjective i
  let F (x : Residue i) := (digitCharacter h).rangeRestrict (record s (rep x))
  have he (x : Axis → ℤ) : F (modOrder i x) = (digitCharacter h).rangeRestrict (record s x) :=
    row_modOrder h (hr _)
  have hadd (x y : Residue i) : F (x+y) = F x + F y := by
    obtain ⟨u,rfl⟩ := modOrder_surjective i x
    obtain ⟨v,rfl⟩ := modOrder_surjective i y
    rw [← modOrder_add,he,he,he,record_add,map_add]
  have hzero : F 0 = 0 := by
    have h₀ := hadd 0 0
    rw [zero_add] at h₀
    exact add_right_cancel (h₀.symm.trans (zero_add _).symm)
  have hx (x : Digits s) : F (reduce i x) = (digitCharacter h).rangeRestrict x := by
    rw [reduce,he,record_lift]
  refine ⟨⟨⟨F,hzero⟩,hadd⟩,?_,hx⟩
  intro ψ
  obtain ⟨x,rfl⟩ := (digitCharacter h).rangeRestrict_surjective ψ
  exact ⟨reduce i x,hx x⟩

end FiniteBorsuk.Hurwitz.Lattice
