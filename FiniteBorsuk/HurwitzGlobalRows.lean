module

public import FiniteBorsuk.HurwitzThinRows
public import FiniteBorsuk.HurwitzGlobalChart
public import FiniteBorsuk.HurwitzGlobalShift
public import FiniteBorsuk.HurwitzBezout
public import FiniteBorsuk.HurwitzSizes

/-!
# The order-five row bound by a single translation modulo q

Write 2a = cA. Primitivity gives an integral E with Re(AE) = 1.
In each row, translate by multiples of c v b A, choosing b to make
the norm increment exactly 2c. The row is fixed by the denominator
inclusion, and the construction works even when q is composite or
even. Thus the row density costs only a constant times 3^ω(q) c.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open Finset FiniteBorsuk.Hurwitz.Lattice
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Quaternion Classical

attribute [local instance] primeFact residueTopology residueDiscrete

variable {i : Frequency}

theorem integer_mod (x : Axis → ℤ) :
    quats i (modOrder i x) =
      quatMap (Int.castRingHom (ZMod (precision i))) ∘ integerTuple x := by
  funext j
  rfl

theorem shifted_lift (i : Frequency) (z : Fin 5 → ℍ[ZMod (precision i)])
    {X : ℍ[ℤ]} (hX : quatMap (Int.castRingHom ℝ) X = frequencies.A i) :
    ∃ w : Axis → ℤ, quats i (modOrder i w) =
        scale z ((frequencies.c i : ℍ[ZMod (precision i)]) *
          quatMap (Int.castRingHom (ZMod (precision i))) X) ∧
      ∀ j, integralTuple w j ∈ K (Arc.α i) := by
  obtain ⟨u,hu⟩ := modOrder_surjective i ((quats i).symm z)
  have hz : quatMap (Int.castRingHom (ZMod (precision i))) ∘ integerTuple u = z := by
    rw [← integer_mod,hu,AddEquiv.apply_symm_apply]
  let y := scale (integerTuple u) ((frequencies.c i : ℍ[ℤ]) * X)
  let w : Axis → ℤ := fun l => Quaternion.equivTuple _ (y l.1) l.2
  have he : integerTuple w = y := by funext j; rfl
  refine ⟨w, ?_, ?_⟩
  · rw [integer_mod,he,← hz]
    funext j
    simp only [y,scale,Function.comp_apply,map_mul,map_natCast]
  · intro j
    rw [← integer_cast,he]
    simp only [Function.comp_apply,y,scale,map_mul,map_natCast,hX, ← frequencies.factor]
    rw [← mul_assoc, mul_two, ← two_mul]
    exact K_lower (frequencies.integral_a i) (frequencies.integral_b i)
      (frequencies.nonzero i) (by
        simpa only [← integer_cast,Function.comp_apply] using integralTuple_mem u j)

abbrev RowImage (i : Frequency) := (digitCharacter (le_refl (precision i))).range

theorem row_quotient {X : ℍ[ℤ]} (hX : quatMap (Int.castRingHom ℝ) X = frequencies.A i) :
    ∃ π : (Fin 5 → ℍ[ZMod (precision i)]) →+ RowImage i,
      Function.Surjective π ∧
      (∀ x : Digits (precision i), π (quats i (reduce i x)) =
        (digitCharacter le_rfl).rangeRestrict x) ∧
      ∀ z, π (scale z ((frequencies.c i : ℍ[ZMod (precision i)]) *
        quatMap (Int.castRingHom (ZMod (precision i))) X)) = 0 := by
  obtain ⟨π,hs,he⟩ := row_factor (le_refl (precision i))
  refine ⟨π.comp (quats i).symm.toAddMonoidHom, hs.comp (quats i).symm.surjective,
    fun x => ?_, fun z => ?_⟩
  · simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply, he]
  · obtain ⟨w,hw,hk⟩ := shifted_lift i z hX
    rw [← hw]
    change π ((quats i).symm (quats i (modOrder i w))) = 0
    rw [AddEquiv.symm_apply_apply, ← reduce_record (le_refl (precision i)),he]
    have ht : (digitCharacter (le_refl (precision i))).rangeRestrict (record (precision i) 0)
        = 0 := by
      rw [show record (precision i) 0 = 0 by
        funext l p
        simp [record,digits],map_zero]
    rw [← ht]
    apply Subtype.ext
    exact (row_eq_iff le_rfl w 0).mpr (fun j => by
      have he₀ : integralTuple 0 j = 0 := by
        change Arc.e.symm (Arc.shift 0) = 0
        rw [Arc.shift_zero,map_zero]
      rw [he₀, sub_zero]
      exact hk j)

variable (A : System)

theorem sharp_rows (i : Frequency) :
    FiberBound ((digitCharacter (le_refl (precision i))).rangeRestrict ∘ A.encode (precision i))
      (((2:ℝ)^20 * 3^(frequencies.q i).primeFactors.card) * (2 * frequencies.c i)) := by
  let : NeZero (precision i) := ⟨i.finite.ne'⟩
  let : Fintype ℍ[ZMod (precision i)] := Fintype.ofEquiv _ (Quaternion.equivTuple _).symm
  obtain ⟨X,E,hX,hE⟩ := primitive_lift (frequencies.integral_A i) (frequencies_primitive i)
  let φ := quatMap (Int.castRingHom (ZMod (precision i)))
  have he : (φ X * φ E).re = 1 := by
    rw [← map_mul]
    change Int.castRingHom (ZMod (precision i)) (X*E).re = 1
    rw [hE,map_one]
  obtain ⟨π,hs,hπ,hker⟩ := row_quotient hX
  obtain ⟨v,hv,hg⟩ := A.global_chart i
  let f := quats i ∘ A.orderPoint i
  have hf : FiberBound f (((2:ℝ)^20 * 3^(frequencies.q i).primeFactors.card) * precision i) := by
    have hd := (A.full_density i).map (by positivity) (quats i).toAddMonoidHom
      (quats i).surjective
    convert hd using 1
    · rfl
    exact congrArg (fun n : ℕ => (2:ℝ)^20 * 3^(frequencies.q i).primeFactors.card * n)
      (frequencies_order i).symm
  have hrow : (digitCharacter (le_refl (precision i))).rangeRestrict ∘ A.encode (precision i) =
      π ∘ f := funext fun x => (hπ (A.encode _ x)).symm
  rw [hrow]
  refine hf.restrict_rows (by positivity) (by positivity) π hs (unitMask v) hg ?_
  intro y T
  have h := global_count (frequencies.content_pos i) hv he T (by
    intro x hx z
    have hm : π x = y := by simpa only [T,mem_filter, mem_univ, true_and] using hx
    simp only [T,mem_filter,mem_univ,true_and,map_add,φ,hker,add_zero, hm])
  exact_mod_cast h

theorem row_density : A.FrameRows (2^21) := by
  intro i y
  refine (A.sharp_rows i y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hc : (1 : ℝ) ≤ frequencies.c i := by exact_mod_cast frequencies.content_pos i
  calc
    _ = 2^21 * (3:ℝ)^(frequencies.q i).primeFactors.card * frequencies.c i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem operator_bound [MeasurableSpace A.Base] [BorelSpace A.Base] :
    A.cylinders.UniformBound (2^20*2^21*2^20) :=
  A.uniform_of_frameRows (by norm_num) A.row_density

end FiniteBorsuk.Hurwitz.Chart.Local.System
