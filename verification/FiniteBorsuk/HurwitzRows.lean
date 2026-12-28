module

public import FiniteBorsuk.HurwitzRestriction

/-!
# The exact row quotient and a lower bound for its size

Equality of rows is tested by pairing with the twenty coordinate
vectors. For the lower bound it suffices to exhibit a cube of distinct
rows. This avoids a covolume computation, at the cost of a constant.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete

lemma phase_one_iff (θ x : ℍ) :
    phase θ x = 1 ↔ ∃ n : ℤ, ⟪θ,x⟫ = n := by
  rw [phase,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [mul_comm, mul_left_inj' (by
      have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)]
  exact_mod_cast Iff.rfl

lemma phase_dual (θ : ℍ) : (∀ x ∈ L, phase θ x = 1) ↔ θ ∈ L := by
  refine ⟨fun h => ?_,fun h x hx => phase_integral h hx⟩
  have hi (j : Fin 4) : ∃ n : ℤ, entries θ j = n := by
    let u := fun k : Fin 4 => if j = k then (1:ℤ) else 0
    have he : ⟪θ,Arc.e.symm (Arc.shift u)⟫ = entries θ j := by
      rw [Quaternion.inner_def,Quaternion.re_mul]
      fin_cases j <;> norm_num [Arc.e,Arc.shift,u,entries]
    rw [← he]
    exact (phase_one_iff _ _).mp (h _ (Arc.shift_mem u))
  choose n hn using hi
  exact ⟨n 0,n 1,n 2,n 3, QuaternionAlgebra.ext (hn 0) (hn 1) (hn 2) (hn 3)⟩

lemma phase_sub_iff (θ x y : ℍ) : phase θ x = phase θ y ↔ phase θ (x-y) = 1 := by
  unfold phase
  rw [inner_sub_right,Complex.ofReal_sub,mul_sub,Complex.exp_sub,div_eq_one_iff_eq
    (Complex.exp_ne_zero _)]

lemma integralTuple_mem (x : Axis → ℤ) (j : Fin 5) : integralTuple x j ∈ L :=
  Arc.shift_mem _

lemma single_tuple (z : ℍ) (hz : z ∈ L) (j : Fin 5) :
    ∃ w, ∀ k, integralTuple w k = if k = j then z else 0 := by
  obtain ⟨v,hv⟩ := Arc.shift_exists hz
  refine ⟨fun i => if i.1 = j then v i.2 else 0, fun k => ?_⟩
  by_cases h : k = j
  · simp only [integralTuple,h,ite_true]
    exact (congrArg Arc.e.symm hv.symm).trans (Arc.e.symm_apply_apply _)
  · simp only [integralTuple,ite_eq_right h]
    exact (congrArg Arc.e.symm Arc.shift_zero).trans (map_zero _)

lemma form_single (x y : Tuple) (j : Fin 5) (z : ℍ)
    (hy : ∀ k, y k = if k = j then z else 0) :
    Chart.form x y = star (x j) * z := by
  simp [Chart.form,hy,mul_ite]

lemma phase_form_iff (θ : ℍ) (x : Tuple) :
    (∀ y, phase θ (Chart.form x (integralTuple y)) = 1) ↔
      ∀ j, x j * θ ∈ L := by
  constructor
  · intro h j
    apply (phase_dual _).mp
    intro z hz
    obtain ⟨y,hy⟩ := single_tuple z hz j
    specialize h y
    rw [form_single x _ j z hy,phase,Hurwitz.phase] at h
    exact h
  · intro h y
    rw [phase,Chart.form,inner_sum,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
    refine prod_eq_one fun j _ => ?_
    rw [Hurwitz.phase]
    exact phase_integral (h j) (integralTuple_mem _ _)

variable {s : ℕ} {i : Frequency}

theorem row_eq_iff (h : precision i ≤ s) (x y : Axis → ℤ) :
    digitCharacter h (record s x) = digitCharacter h (record s y) ↔
      ∀ j, integralTuple x j - integralTuple y j ∈ K (Arc.α i) := by
  have he : digitCharacter h (record s x) = digitCharacter h (record s y) ↔
      ∀ z, phase (Arc.α i) (Chart.form (integralTuple x - integralTuple y) (integralTuple z)) = 1 := by
    rw [show digitCharacter h (record s x) = digitCharacter h (record s y) ↔
        ∀ z, digitCharacter h (record s x) (record s z) =
          digitCharacter h (record s y) (record s z) from
      ⟨fun he _ => by rw [he],fun he => AddChar.ext _ _ fun t => by
        obtain ⟨z,rfl⟩ := record_surjective s t
        exact he z⟩]
    apply forall_congr'
    intro z
    rw [character_apply,character_apply,digitWave_of_record h,digitWave_of_record h,phase_sub_iff]
    simp only [Chart.form,Pi.sub_apply,star_sub,sub_mul,sum_sub_distrib]
  rw [he,phase_form_iff]
  exact ⟨fun h j => ⟨L.sub_mem (integralTuple_mem _ _) (integralTuple_mem _ _),h j⟩,
    fun h j => (h j).2⟩

lemma integralTuple_entries (x : Axis → ℤ) (j : Fin 5) (l : Fin 4) :
    entries (integralTuple x j) l = (x (j,l) : ℝ) := by
  fin_cases l <;> rfl

private def cubeRep {m : ℕ} (v : Axis → Fin m) : Axis → ℤ := fun j => (v j).val

private lemma cube_difference {m : ℕ} (v w : Axis → Fin m) (j : Fin 5) :
    ‖integralTuple (cubeRep v) j - integralTuple (cubeRep w) j‖ ≤ 2 * ((m:ℝ)-1) := by
  have hu (x : Axis → Fin m) (l) : ((x l).val:ℝ) + 1 ≤ m := by
    exact_mod_cast (x l).isLt
  have hn (x : Axis → Fin m) (l) := Nat.cast_nonneg (α := ℝ) (x l).val
  apply norm_bound (by linarith [hu v (j,0),hn v (j,0)])
  intro l
  rw [entries_sub,integralTuple_entries,integralTuple_entries,cubeRep,cubeRep,Int.cast_natCast,
    Int.cast_natCast,abs_le]
  constructor <;> linarith [hu v (j,l),hu w (j,l),hn v (j,l),hn w (j,l)]

private lemma cube_injective {m : ℕ} (h : precision i ≤ s)
    (hm : (m:ℝ) < ‖frequencies.a i‖ / 2 + 1) :
    Function.Injective (fun v : Axis → Fin m =>
      digitCharacter h (record s (cubeRep v))) := by
  intro v w he
  have hK := (row_eq_iff h (cubeRep v) (cubeRep w)).mp he
  have heq (j : Fin 5) : integralTuple (cubeRep v) j = integralTuple (cubeRep w) j := by
    by_contra hn
    have hl := K_spacing (frequencies.integral_a i) (frequencies.integral_b i)
      (frequencies.nonzero i) (frequencies_reduced i) (hK j) hn
    linarith [cube_difference v w j]
  funext k
  have hx := congrArg (fun z => entries z k.2) (heq k.1)
  simp only [integralTuple_entries,cubeRep,Int.cast_natCast] at hx
  apply Fin.ext
  exact_mod_cast hx

theorem image_lower (h : precision i ≤ s) :
    (‖frequencies.a i‖^10)^2 ≤ (2:ℝ)^20 * Fintype.card (digitCharacter h).range := by
  let m := ⌈‖frequencies.a i‖ / 2⌉₊
  let f (v : Axis → Fin m) : (digitCharacter h).range :=
    (digitCharacter h).rangeRestrict (record s (cubeRep v))
  have hinj : Function.Injective f := fun _ _ e => cube_injective h
    (Nat.ceil_lt_add_one (by positivity)) (congrArg Subtype.val e)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Axis = 20 by decide] at hcard
  have hm : ‖frequencies.a i‖ / 2 ≤ (m:ℝ) := Nat.le_ceil _
  rw [← pow_mul]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖frequencies.a i‖ ≤ 2*m)
      (10*2)) ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hcard

namespace Cylinders

variable (A : Cylinders)

/-- The two remaining density inequalities in the second-limit estimate.
For the column bound, one may first project to the full modulus q,
then average the density over the fibers of the column map. -/
structure Densities (P Q : ℝ) : Prop where
  row : ∀ j i, FiberBound (rowMap (A.allowed j (max j (precision i)))
      (digitCharacter (le_max_right j (precision i))))
    (P * 3^(frequencies.q i).primeFactors.card * (frequencies.c i:ℝ)^2)
  column : ∀ j i, FiberBound (columnMap (A.allowed j (max j (precision i)))
      (digitCharacter (le_max_right j (precision i))))
    (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i)

theorem uniform_of_densities {P Q : ℝ} (hp : 0 ≤ P) (hc : A.Densities P Q) :
    A.UniformBound (2^20*P*Q) :=
  A.uniform_of_counts (by positivity) hp fun j i =>
    ⟨image_lower _,hc.row j i,hc.column j i⟩

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
