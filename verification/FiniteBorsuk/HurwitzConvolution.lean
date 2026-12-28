module

public import FiniteBorsuk.HurwitzColumns
public import FiniteBorsuk.HurwitzLiftLaw

/-!
# A finite criterion without the lift noise

The unmarked digit law at a fixed cutoff is obtained by adding
independent noise to the exact chart law. After either additive
projection, convolution cannot increase the largest atom.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete
  arithmeticBorel digitsMetric

theorem fiberBound_iff {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {D : ℝ} :
    FiberBound f D ↔ ∀ y, (∑ x, if f x = y then (1:ℝ) else 0) / Fintype.card X ≤
      D / Fintype.card Y := by
  unfold FiberBound
  apply forall_congr'
  intro y
  rw [sum_boole,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]

variable {i : Frequency} {s : ℕ}

lemma modOrder_record {x y : Axis → ℤ} (h : precision i ≤ s) (he : record s x = record s y) :
    modOrder i x = modOrder i y := by
  have he' : record (precision i) x = record (precision i) y := digits_nested h he
  have hd := (record_eq _ _ _).mp he'.symm
  have hm : precision i ∣ System.modulus (precision i) := System.dvd_modulus i.finite
  funext k
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    (dvd_trans (by exact_mod_cast hm) (hd k))

lemma reduce_record (h : precision i ≤ s) (x : Axis → ℤ) :
    reduce i (record s x) = modOrder i x :=
  modOrder_record h (record_lift _ _)

lemma reduce_add (h : precision i ≤ s) (x y : Digits s) :
    reduce i (x+y) = reduce i x + reduce i y := by
  obtain ⟨u,rfl⟩ := record_surjective s x
  obtain ⟨v,rfl⟩ := record_surjective s y
  rw [← record_add,reduce_record h,reduce_record h,reduce_record h,modOrder_add]

def reduceHom (h : precision i ≤ s) : Digits s →+ Residue i where
  toFun := reduce i
  map_zero' := by
    have he := reduce_add h 0 0
    rw [zero_add] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  map_add' := reduce_add h

end FiniteBorsuk.Hurwitz.Lattice

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete
  arithmeticBorel digitsMetric

variable (A : System) [MeasurableSpace A.Base] [BorelSpace A.Base]
  {s j : ℕ} {H : Type} [AddCommGroup H] [Fintype H] {D : ℝ}

theorem lift_bound (h : j ≤ s) (π : Digits s →+ H)
    (hf : FiberBound (π ∘ A.encode s) D) :
    FiberBound (fun x : ↥(A.cylinders.allowed j s) => π x.val) D := by
  have := A.compact
  have := A.metrizable
  let _ : Nonempty ↥(A.cylinders.allowed j s) := (A.cylinders.allowed_nonempty j s).to_subtype
  rw [fiberBound_iff] at hf ⊢
  intro y
  let f (t : Digits s) := if π t = y then (1:ℝ) else 0
  let F (z : A.Base × Arithmetic) := f (digits s (liftArithmetic A.arithmetic j z))
  have hc : Continuous F := (continuous_of_discreteTopology (f := f)).comp
    ((continuous_arithmetic_digits s).comp (continuous_liftArithmetic _ A.continuous_arithmetic j))
  have hi : Integrable F (A.law.prod uniformArithmetic) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, F z ∂A.law.prod uniformArithmetic) =
      (∑ x : ↥(A.cylinders.allowed j s), f x.val) / Fintype.card ↥(A.cylinders.allowed j s) := by
    rw [Fintype.card_coe,Finset.sum_coe_sort]
    exact A.lift_average h f
  change (∑ x : ↥(A.cylinders.allowed j s), f x.val) / _ ≤ _
  rw [← he,integral_prod_symm _ hi]
  have hb (w : Arithmetic) :
      (∫ x, F (x,w) ∂A.law) ≤ D / Fintype.card H := by
    let t := digits s ((RealTransfer.System.modulus j : Arithmetic) * w)
    let g (a : A.Residues (primesThrough s) s) :=
      if π (A.encode s a) = y - π t then (1:ℝ) else 0
    have hF (x : A.Base) : F (x,w) = g (A.projection (primesThrough s) s x) := by
      have hadd : digits s (liftArithmetic A.arithmetic j (x,w)) =
          digits s (A.arithmetic x) + t := by
        funext k p
        exact map_add (PadicInt.toZModPow s) _ _
      change f (digits s (liftArithmetic A.arithmetic j (x,w))) = _
      rw [hadd,A.digits_eq]
      simp only [f,g,map_add,eq_sub_iff_add_eq]
    simp_rw [hF]
    rw [A.integral_projection]
    exact hf (y - π t)
  exact (integral_mono hi.integral_prod_right (integrable_const _) hb).trans_eq (by simp)

theorem exact_estimates {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hr : ∀ i s (h : precision i ≤ s),
      FiberBound ((digitCharacter h).rangeRestrict ∘ A.encode s)
        (P * 3^(frequencies.q i).primeFactors.card * (frequencies.c i:ℝ)^2))
    (hf : ∀ i s (h : precision i ≤ s),
      FiberBound (reduceHom h ∘ A.encode s)
        (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i)) :
    A.cylinders.UniformBound (2^20*P*Q) := by
  apply A.cylinders.uniform_of_row_full hp hq
  · intro j i
    have hh := le_max_right j (precision i)
    exact A.lift_bound (le_max_left j (precision i)) (digitCharacter hh).rangeRestrict
      (hr i _ hh)
  · intro j i
    have hh := le_max_right j (precision i)
    exact A.lift_bound (le_max_left j (precision i)) (reduceHom hh) (hf i _ hh)

end FiniteBorsuk.Hurwitz.Chart.Local.System
