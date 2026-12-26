module

public import FiniteBorsuk.HurwitzMajor

/-!
# The finite character map

Lifting digit sums need not be additive. Reduction at the order of
the character makes the error invisible. This gives a homomorphism
into the character group of all digit tuples.
-/

@[expose] public noncomputable section
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete

lemma record_add (s : ℕ) (a b : Axis → ℤ) :
    record s (a+b) = record s a + record s b := by
  funext i p
  simp [record,digits]

lemma integralTuple_add (x y : Axis → ℤ) : integralTuple (x+y) = integralTuple x + integralTuple y := by
  funext i
  exact (congrArg Arc.e.symm (Arc.shift_add (fun k => x (i,k)) (fun k => y (i,k)))).trans
    (map_add _ _ _)

lemma phase_add (θ x y : ℍ) : phase θ (x+y) = phase θ x * phase θ y := by
  rw [phase,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

variable {s : ℕ} {i : Frequency}

lemma digitWave_of_record (h : precision i ≤ s) (x y : Axis → ℤ) :
    digitWave s i (record s x) (record s y) =
      phase (Arc.α i) (Chart.form (integralTuple x) (integralTuple y)) := by
  have he (z : Axis → ℤ) : record (precision i) (lift s (record s z)) = record (precision i) z :=
    digits_nested h (record_lift s (record s z))
  exact phase_congruent i (he x) (he y)

lemma digitWave_add_left (h : precision i ≤ s) (x y z : Digits s) :
    digitWave s i (x+y) z = digitWave s i x z * digitWave s i y z := by
  obtain ⟨u,rfl⟩ := record_surjective s x
  obtain ⟨v,rfl⟩ := record_surjective s y
  obtain ⟨w,rfl⟩ := record_surjective s z
  rw [← record_add,digitWave_of_record h,digitWave_of_record h,digitWave_of_record h,
    integralTuple_add,Chart.form_add_left,phase_add]

lemma digitWave_add_right (h : precision i ≤ s) (x y z : Digits s) :
    digitWave s i x (y+z) = digitWave s i x y * digitWave s i x z := by
  obtain ⟨u,rfl⟩ := record_surjective s x
  obtain ⟨v,rfl⟩ := record_surjective s y
  obtain ⟨w,rfl⟩ := record_surjective s z
  rw [← record_add,digitWave_of_record h,digitWave_of_record h,digitWave_of_record h,
    integralTuple_add,Chart.form_add_right,phase_add]

lemma digitWave_ne_zero (x y : Digits s) : digitWave s i x y ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_digitWave]; exact zero_lt_one)

def digitCharacter (h : precision i ≤ s) : Digits s →+ AddChar (Digits s) ℂ where
  toFun x :=
    { toFun := digitWave s i x
      map_zero_eq_one' := by
        apply mul_left_cancel₀ (digitWave_ne_zero (i := i) x 0)
        rw [← digitWave_add_right h,zero_add,mul_one]
      map_add_eq_mul' := digitWave_add_right h x }
  map_zero' := by
    refine AddChar.ext _ _ fun z => ?_
    change digitWave s i 0 z = 1
    apply mul_left_cancel₀ (digitWave_ne_zero (i := i) 0 z)
    rw [← digitWave_add_left h,zero_add,mul_one]
  map_add' x y := AddChar.ext _ _ (digitWave_add_left h x y)

theorem character_apply (h : precision i ≤ s) (x y : Digits s) :
    digitCharacter h x y = digitWave s i x y := rfl

end FiniteBorsuk.Hurwitz.Lattice
