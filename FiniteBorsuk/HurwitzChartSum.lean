module

public import FiniteBorsuk.HurwitzCharacters
public import FiniteBorsuk.HurwitzFiveTransfer
public import FiniteBorsuk.HurwitzPullback

/-!
# The finite character sum on the Heisenberg chart

The two definitions of the modulus agree. We can compute a character
from any level whose modulus kills that frequency. Orthogonality then
detects the exact event defining the incidence measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer (primesThrough)
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Quaternion Classical NNReal RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz

attribute [local instance] Chart.Local.primeFact boolMetric residueTopology residueDiscrete

namespace Lattice

attribute [local instance] ambientMetric ambientMeas digitsMetric observationMeas

theorem modulus_eq (j : ℕ) : modulus j = RealTransfer.System.modulus j := by
  have mem (p : Nat.Primes) : p ∈ primesThrough j ↔ p.val ≤ j := by
    rw [primesThrough, Set.Finite.mem_toFinset]
    rfl
  symm
  unfold RealTransfer.System.modulus modulus
  refine Finset.prod_bij (fun p _ => p.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    have hp : p.val.val ≤ j := (mem _).mp p.prop
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), p.val.prop⟩
  · intro p _ q _ h
    exact Subtype.ext (Subtype.ext h)
  · intro p hp
    obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
    let w : Nat.Primes := ⟨p,hp⟩
    have ht : w ∈ primesThrough j := by
      rw [primesThrough, Set.Finite.mem_toFinset]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp h)
    exact ⟨⟨_,ht⟩, Finset.mem_univ _,rfl⟩

instance modulus_ne (j : ℕ) : NeZero (modulus j) :=
  ⟨by rw [modulus_eq]; exact (RealTransfer.System.modulus_pos j).ne'⟩

theorem phase_at_level {i : Frequency} {j : ℕ} (hi : addOrderOf i.val ∣ modulus j)
    {x x' y y' : Axis → ℤ} (hx : record j x = record j x') (hy : record j y = record j y') :
    phase (Arc.α i) (Chart.form (integralTuple x) (integralTuple y)) =
      phase (Arc.α i) (Chart.form (integralTuple x') (integralTuple y')) := by
  have h : (RealTransfer.System.modulus j:ℝ) • Arc.α i ∈ L := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,← order_dvd_iff, ← modulus_eq,
      show order (Arc.α i) = addOrderOf i.val from congrArg addOrderOf (frequencies_residue i)]
    exact hi
  obtain ⟨u,hu,he⟩ := congruent_form hx hy
  rw [he,phase,inner_add_right,real_inner_smul_right, ← real_inner_smul_left,
    Complex.ofReal_add,mul_add,Complex.exp_add,← phase,← phase,phase_integral h hu,mul_one]

theorem digitWave_eq {i : Frequency} {j : ℕ} (hi : addOrderOf i.val ∣ modulus j)
    (x y : Arithmetic) :
    digitWave (precision i) i (digits (precision i) x) (digits (precision i) y) =
      digitWave j i (digits j x) (digits j y) := by
  let s := max (precision i) j
  let u (x : Arithmetic) := lift s (digits s x)
  have h (x : Arithmetic) (r : ℕ) (hr : r ≤ s) :
      record r (lift r (digits r x)) = record r (u x) := by
    rw [record_lift]
    exact digits_nested hr (record_lift _ _).symm
  exact (phase_congruent i (h x _ (le_max_left _ _)) (h y _ (le_max_left _ _))).trans
    (phase_at_level hi (h x _ (le_max_right _ _)) (h y _ (le_max_right _ _))).symm

def integerTuple (x : Axis → ℤ) : Fin 5 → ℍ[ℤ] :=
  fun i => ⟨x (i,0),x (i,1),x (i,2),x (i,3)⟩

theorem integer_cast (x : Axis → ℤ) :
    Chart.quatMap (Int.castRingHom ℝ) ∘ integerTuple x = integralTuple x := by
  funext i
  rfl

theorem index_cast_int (z : ℍ[ℤ]) (k : Fin 4) :
    Arc.index (Chart.quatMap (Int.castRingHom ℝ) z) k = Quaternion.equivTuple _ z k := by
  fin_cases k <;> simp [Arc.index, entries, Chart.quatMap, Quaternion.equivTuple]

theorem modulus_dvd_iff (j : ℕ) (n : ℤ) :
    (modulus j:ℤ) ∣ n ↔ ∀ p : primesThrough j, (n : ZMod (p.val.val^j)) = 0 := by
  rw [modulus_eq]
  have he := RealTransfer.System.record_eq j (fun _ => n) (fun _ => 0)
  simp only [sub_zero, forall_const] at he
  refine he.symm.trans ?_
  constructor
  · intro h p
    simpa only [RealTransfer.System.record, RealTransfer.System.digits, Pi.intCast_apply,
      map_intCast, Int.cast_zero, map_zero] using congrFun (congrFun h 0) p
  · intro h
    funext i p
    simpa only [RealTransfer.System.record, RealTransfer.System.digits, Pi.intCast_apply,
      map_intCast, Int.cast_zero, map_zero] using h p

theorem divisible_form (j : ℕ) (x y : Axis → ℤ) :
    (∀ i, (modulus j:ℤ) ∣ Arc.index (Chart.form (integralTuple x) (integralTuple y)) i) ↔
      ∀ p : primesThrough j,
        Chart.form (Chart.quatMap (Int.castRingHom (ZMod (p.val.val^j))) ∘ integerTuple x)
          (Chart.quatMap (Int.castRingHom (ZMod (p.val.val^j))) ∘ integerTuple y) = 0 := by
  rw [← integer_cast, ← integer_cast, ← Chart.quatMap_form]
  simp_rw [index_cast_int, modulus_dvd_iff, ← Chart.quatMap_form]
  rw [forall_comm]
  apply forall_congr'
  intro p
  generalize Chart.form (integerTuple x) (integerTuple y) = z
  constructor
  · intro h
    exact QuaternionAlgebra.ext (h 0) (h 1) (h 2) (h 3)
  · intro h k
    have he := congrArg (fun q => Quaternion.equivTuple _ q k) h
    fin_cases k <;> exact he

end Lattice

namespace Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice
attribute [local instance] ambientMetric ambientMeas baseMeas baseMetric
local instance borelBase (A : System) : BorelSpace A.Base := ⟨rfl⟩

variable (A : System)

def rep (j : ℕ) (x : A.Base) := lift j (digits j (A.arithmetic x))

theorem rep_reduce (j : ℕ) (x : A.Base) (p : primesThrough j) :
    quatMap (Int.castRingHom (ZMod (p.val.val^j))) ∘ integerTuple (A.rep j x) =
      point (Heis.equiv ((A p.val).proj j (x p.val))) := by
  have he : record j (A.rep j x) = A.encode j (A.projection (primesThrough j) j x) :=
    (record_lift _ _).trans (A.digits_eq j x)
  funext i
  apply (Quaternion.equivTuple _).injective
  funext k
  have h : (A.rep j x (i,k) : ZMod (p.val.val^j)) =
      A.encode j (A.projection (primesThrough j) j x) (i,k) p := by
    simpa only [record,digits, Pi.intCast_apply, map_intCast] using congrFun (congrFun he (i,k)) p
  fin_cases k <;> exact h

theorem event_iff (j : ℕ) (b : A.Base × A.Base) :
    (∀ i, (modulus j:ℤ) ∣ Arc.index
        (form (integralTuple (A.rep j b.1)) (integralTuple (A.rep j b.2))) i) ↔
      b ∈ A.pairEvent j := by
  rw [divisible_form]
  simp_rw [A.rep_reduce]
  rfl

theorem weight_eq (j : ℕ) :
    (weight (primesThrough j) j : ℝ) = (modulus j : ℝ)^4 := by
  rw [weight, modulus_eq, RealTransfer.System.modulus, NNReal.coe_prod,
    Finset.prod_subtype (primesThrough j) (p := fun p => p ∈ primesThrough j)
      (fun _ => Iff.rfl), Nat.cast_prod, ← Finset.prod_pow]
  · simp
  · infer_instance

def character (i : Frequency) (b : A.Base × A.Base) : ℂ :=
  digitWave (precision i) i (digits (precision i) (A.arithmetic b.1))
    (digits (precision i) (A.arithmetic b.2))

theorem character_sum (j : ℕ) (b : A.Base × A.Base) :
    ∑ a, A.character (RationalGrid.embed (modulus j) a) b =
      if b ∈ A.pairEvent j then (modulus j : ℂ)^4 else 0 := by
  have h := RationalGrid.phase_sum (modulus j) (integral_form (A.rep j b.1) (A.rep j b.2))
  simp_rw [A.event_iff j b] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  have hi : addOrderOf (RationalGrid.embed (modulus j) a).val ∣ modulus j :=
    RationalGrid.fraction_order _ _
  exact digitWave_eq hi _ _

end Chart.Local.System
end FiniteBorsuk.Hurwitz
