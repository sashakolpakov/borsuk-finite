module

public import FiniteBorsuk.HurwitzOrderCounts
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Uniformity after reduction to the actual additive order

The Chinese remainder factors of q see exactly the chart projections
at the exponents vₚ(q). Their equal-fiber relations are invariant under
left translation, so the full residue bound is purely a size estimate
for the distinct image modulo q.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice
attribute [local instance] primeFact residueTopology residueDiscrete

abbrev Factors (i : Frequency) := ↥(precision i).primeFactors

abbrev factorPrime {i : Frequency} (p : Factors i) : primesThrough (precision i) :=
  by
    let r : Nat.Primes := ⟨p.val,(Nat.mem_primeFactors.mp p.prop).1⟩
    have hm : r ∈ primesThrough (precision i) := by
      rw [primesThrough,Set.Finite.mem_toFinset]
      exact Nat.le_of_dvd (show 0 < precision i from i.finite)
        (Nat.mem_primeFactors.mp p.prop).2.1
    exact ⟨r,hm⟩

def exponent {i : Frequency} (p : Factors i) := (precision i).factorization p.val

lemma exponent_le {i : Frequency} (p : Factors i) : exponent p ≤ precision i := by
  have he : p.val ^ exponent p ∣ precision i := Nat.ordProj_dvd _ _
  exact (Nat.lt_two_pow_self (n := exponent p)).le.trans
    ((Nat.pow_le_pow_left (factorPrime p).val.prop.two_le _).trans (Nat.le_of_dvd i.finite he))

variable (A : System)

abbrev Frame (i : Frequency) := A.Residues (primesThrough (precision i)) (precision i)

def orderPoint (i : Frequency) (x : A.Frame i) : Residue i :=
  reduceHom (le_refl (precision i)) (A.encode (precision i) x)

def lower {i : Frequency} (p : Factors i) (x : A.Frame i) :=
  (A (factorPrime p).val).trunc (exponent_le p) (x (factorPrime p))

lemma lower_mul {i : Frequency} (p : Factors i) (a x : A.Frame i) :
    A.lower p (a*x) = A.lower p a * A.lower p x := map_mul _ _ _

lemma read_order {i : Frequency} (p : Factors i) (x : A.Frame i) (k : Axis) :
    ZMod.equivPi (precision i) i.finite.ne' (A.orderPoint i x k) p =
      (A (factorPrime p).val).read (exponent p) (A.lower p x) k := by
  let a := lift (precision i) (A.encode (precision i) x)
  have he : record (precision i) a = A.encode (precision i) x := record_lift _ _
  have hx : (a k : ZMod ((factorPrime p).val.val^precision i)) =
      (A (factorPrime p).val).read (precision i) (x (factorPrime p)) k := by
    let r := (factorPrime p).val
    have hh := congrFun (congrFun he k) (factorPrime p)
    have hc := map_intCast (PadicInt.toZModPow (p := r.val) (precision i)) (a k)
    exact hc.symm.trans hh
  change ZMod.equivPi (precision i) (show precision i ≠ 0 from i.finite.ne') (a k : ZMod (precision i)) p = _
  rw [map_intCast,Pi.intCast_apply,lower,← IntegralFrame.read_trunc,← hx]
  exact (map_intCast (IntegralFrame.cast (factorPrime p).val.val (exponent_le p)) (a k)).symm

theorem orderPoint_eq_iff {i : Frequency} (x y : A.Frame i) :
    A.orderPoint i x = A.orderPoint i y ↔
      ∀ p : Factors i, point (Heis.equiv (A.lower p x)) = point (Heis.equiv (A.lower p y)) := by
  constructor
  · intro he p
    funext k
    apply (Quaternion.equivTuple _).injective
    funext l
    exact (A.read_order p x (k,l)).symm.trans
      ((congrArg (fun z => ZMod.equivPi (precision i) i.finite.ne' z p) (congrFun he (k,l))).trans
        (A.read_order p y (k,l)))
  · intro he
    funext k
    apply (ZMod.equivPi (precision i) i.finite.ne').injective
    funext p
    rw [A.read_order,A.read_order,IntegralFrame.read,IntegralFrame.read,he p]

theorem orderPoint_invariant {i : Frequency} (a x y : A.Frame i) :
    A.orderPoint i x = A.orderPoint i y ↔
      A.orderPoint i (a*x) = A.orderPoint i (a*y) := by
  rw [A.orderPoint_eq_iff,A.orderPoint_eq_iff]
  refine forall_congr' fun p => ?_
  rw [A.lower_mul,A.lower_mul]
  exact Heis.point_eq_mul ((A (factorPrime p).val).hyp (exponent p)) _ _ _

def FullSize (Q : ℝ) : Prop :=
  ∀ i, (Fintype.card (Residue i) : ℝ) ≤
    (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i) *
      (univ.image (A.orderPoint i)).card

theorem frameFull_of_size {Q : ℝ} (h : A.FullSize Q) : A.FrameFull Q := by
  intro i
  change FiberBound (A.orderPoint i) _
  rw [fiberBound_iff]
  intro y
  let f (z : Residue i) := if z = y then (1:ℝ) else 0
  have hi := uniform_image (A.orderPoint i) A.orderPoint_invariant f
  let T := univ.image (A.orderPoint i)
  have ht : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (univ_nonempty.image _).card_pos
  have hs : (∑ z ∈ T, f z) ≤ 1 := by simp [f]; split <;> simp
  have hl : (∑ x, if A.orderPoint i x = y then (1:ℝ) else 0) / Fintype.card (A.Frame i)
      = (∑ z ∈ T, f z) / T.card := by simpa only [f] using hi
  refine le_trans (le_of_eq ?_) (hl.le.trans ?_)
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : A.orderPoint i x = y <;> simp [hx]
  apply (div_le_div_iff₀ ht (by positivity)).mpr
  exact (mul_le_of_le_one_left (by positivity) hs).trans (h i)

end FiniteBorsuk.Hurwitz.Chart.Local.System
