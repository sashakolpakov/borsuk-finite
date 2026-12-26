module

public import FiniteBorsuk.HurwitzKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite quaternionic character inversion

For a positive integer m, enumerate all frequencies killed by m using
four residues. Their sum is the indicator of divisibility in all four
integer coordinates multiplied by m raised to the fourth power.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Lattice

open MeasureTheory Filter Topology
open scoped Classical Quaternion RealInnerProductSpace

namespace RationalGrid

variable (m : ℕ) [NeZero m]

def fraction (k : Arc.Shift) : ℍ := (m:ℝ)⁻¹ • Arc.e.symm (Arc.shift k)

theorem clears_fraction (k : Arc.Shift) :
    (m:ℝ) • fraction m k = Arc.e.symm (Arc.shift k) :=
  smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne m)) _

theorem fraction_mem (k : Arc.Shift) :
    fraction m k ∈ L ↔ ∀ i, (m:ℤ) ∣ k i := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Arc.shift_exists h
    have he := congrArg Arc.e (clears_fraction m k)
    rw [map_smul, hl, LinearIsometryEquiv.apply_symm_apply] at he
    intro i
    refine ⟨l i,?_⟩
    have hi := congrArg (fun x : Arch => x i) he.symm
    change (k i : ℝ) = m * (l i:ℝ) at hi
    exact_mod_cast hi
  · intro h
    choose l hl using h
    have he : Arc.shift k = (m:ℝ) • Arc.shift l := by
      ext i
      change (k i : ℝ) = m * (l i:ℝ)
      rw [hl]
      push_cast
      rfl
    rw [fraction, he, map_smul, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
    exact Arc.shift_mem _

theorem fraction_eq (k l : Arc.Shift) :
    residue (fraction m k) = residue (fraction m l) ↔
      ∀ i, (k i : ZMod m) = (l i : ZMod m) := by
  rw [← sub_eq_zero, ← map_sub, show fraction m k - fraction m l = fraction m (k-l) by
    rw [fraction,fraction,fraction,Arc.shift_sub,map_sub,smul_sub]]
  refine (QuotientAddGroup.eq_zero_iff _).trans ((fraction_mem m _).trans ?_)
  exact forall_congr' fun i => by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl

theorem fraction_order (k : Arc.Shift) : addOrderOf (residue (fraction m k)) ∣ m := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    clears_fraction]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (Arc.shift_mem _)

abbrev Row := Fin 4 → ZMod m

def representative (a : Row m) : Arc.Shift := fun i => (a i).val

def embed : Row m ↪ Frequency where
  toFun a := ⟨residue (fraction m (representative m a)),
    Nat.pos_of_dvd_of_pos (fraction_order m _) (NeZero.pos _)⟩
  inj' := by
    intro a b h
    have he := (fraction_eq m (representative m a) (representative m b)).mp
      (congrArg Frequency.val h)
    exact funext fun i => by simpa [representative] using he i

theorem range_embed : Set.range (embed m) = {i | addOrderOf i.val ∣ m} := by
  ext i
  constructor
  · rintro ⟨a,rfl⟩
    exact fraction_order m _
  · intro hi
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup i.val
    change residue x = i.val at hx
    change addOrderOf i.val ∣ m at hi
    rw [← hx, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ] at hi
    obtain ⟨k,hk⟩ := Arc.shift_exists ((QuotientAddGroup.eq_zero_iff _).mp hi)
    have h : fraction m k = x := by
      rw [fraction, ← hk, LinearIsometryEquiv.symm_apply_apply, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]
    let a : Row m := fun i => (k i : ZMod m)
    refine ⟨a, Frequency.ext ?_⟩
    exact ((fraction_eq m (representative m a) k).mpr (fun r => by
      simp [representative, a])).trans (by rw [h,hx])

theorem phase_eq {x y u : ℍ} (h : residue x = residue y) (hu : u ∈ L) :
    phase x u = phase y u := by
  have hd : x-y ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp h
  rw [show x = y + (x-y) by abel, phase,inner_add_left,Complex.ofReal_add,mul_add,
    Complex.exp_add,← phase,← phase,phase_integral hd hu,mul_one]

theorem phase_fraction (k : Arc.Shift) {u : ℍ} (hu : u ∈ L) :
    phase (fraction m k) u =
      ∏ i, ZMod.stdAddChar ((k i : ZMod m) * (Arc.index u i : ZMod m)) := by
  have hp : ⟪Arc.e.symm (Arc.shift k),u⟫ =
      ∑ i, (k i:ℝ) * (Arc.index u i:ℝ) := by
    simp_rw [Arc.index_cast hu]
    rw [Fin.sum_univ_four, Quaternion.inner_def, Quaternion.re_mul]
    simp [entries, Arc.e, Arc.shift_apply]
  rw [phase, fraction, real_inner_smul_left, hp, Finset.mul_sum, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem phase_sum {u : ℍ} (hu : u ∈ L) :
    ∑ a, phase (Arc.α (embed m a)) u =
      if ∀ i, (m:ℤ) ∣ Arc.index u i then (m:ℂ)^4 else 0 := by
  have he (a : Row m) : phase (Arc.α (embed m a)) u =
      ∏ i, ZMod.stdAddChar (a i * (Arc.index u i : ZMod m)) := by
    rw [phase_eq (y := fraction m (representative m a)) (frequencies_residue _) hu,
      phase_fraction _ _ hu]
    simp [representative]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i : Fin 4 => fun x : ZMod m =>
    ZMod.stdAddChar (x * (Arc.index u i : ZMod m)))]
  simp_rw [fun i => AddChar.sum_mulShift (Arc.index u i : ZMod m)
    (ZMod.isPrimitive_stdAddChar _), ZMod.card, Nat.cast_ite, Nat.cast_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Finset.prod_ite_zero]
  simp

theorem spectral_sum (k : Frequency × Arch → ℝ) (hk : Integrable k spectral) :
    (∫ z, (Prod.fst ⁻¹' {i : Frequency | addOrderOf i.val ∣ m}).indicator k z ∂spectral) =
      ∑ a, ∫ x, k (embed m a,x) := by
  let S := Finset.univ.map (embed m)
  let C := {i : Frequency | addOrderOf i.val ∣ m}
  have he : C = (S : Set Frequency) := by
    rw [show C = Set.range (embed m) from (range_embed m).symm]
    ext i
    simp [S]
  have hc : MeasurableSet C := trivial
  let F (i : Frequency) := ∫ x, k (i,x)
  have hi : Integrable F Measure.count := hk.integral_prod_left
  rw [spectral, integral_prod _ (hk.indicator (measurable_fst hc))]
  have ht (i : Frequency) :
      (∫ x, (Prod.fst ⁻¹' C).indicator k (i,x)) = C.indicator F i := by
    by_cases h : i ∈ C <;> simp [h, F]
  change (∫ i, ∫ x, (Prod.fst ⁻¹' C).indicator k (i,x) ∂volume ∂Measure.count) = _
  simp_rw [ht]
  rw [integral_indicator hc, he, setIntegral_finset S hi.integrableOn]
  simp [S, Finset.sum_map, measureReal_def, F]

end RationalGrid
end FiniteBorsuk.Hurwitz.Lattice
