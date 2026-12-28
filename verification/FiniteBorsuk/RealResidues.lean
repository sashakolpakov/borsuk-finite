module

public import FiniteBorsuk.RealEuler
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.Matrix

/-!
# Uniform residue counts for a translation-invariant law

An elementary averaging argument relates the finite products to Haar
probabilities. It only needs the target event to be measurable.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.RealTransfer

open MeasureTheory
open scoped Classical NNReal

theorem measure_lower_of_quotient {G V : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [AddGroup V] [Fintype V]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (f : G →+ V) (hf : Function.Surjective f)
    {U : Set G} (hU : MeasurableSet U) (E : V → Prop) (he : ∀ x, E (f x) → x ∈ U) :
    (∑ t, bit (E t) : ℕ) ≤ (Fintype.card V : ℝ) * μ.real U := by
  choose lift hlift using hf
  let g : G → ℝ := U.indicator 1
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hU
  let q (t : V) (x : G) := g (lift t + x)
  have hq (t : V) (_ : t ∈ Finset.univ) : Integrable (q t) μ :=
    (measurePreserving_add_left μ (lift t)).integrable_comp_of_integrable hg
  have upper (x : G) : ((∑ t, bit (E t) : ℕ) : ℝ) ≤ ∑ t, q t x := by
    rw [← Equiv.sum_comp (Equiv.addRight (f x)) (fun t => bit (E t)), Nat.cast_sum]
    apply Finset.sum_le_sum
    intro t _
    change ((bit (E (t + f x))) : ℝ) ≤ g (lift t + x)
    by_cases h : E (t + f x)
    · have h' := he (lift t + x) (by rw [map_add, hlift]; exact h)
      simp [g, bit, h, h']
    · simp only [bit, h, ite_false, Nat.cast_zero, g, Set.indicator_apply, Pi.one_apply]
      split <;> norm_num
  have hi (t : V) : ∫ x, q t x ∂μ = μ.real U :=
    (integral_add_left_eq_self g (lift t)).trans (integral_indicator_one hU)
  have H := integral_mono (integrable_const _) (integrable_finsetSum _ hq) upper
  rw [integral_finsetSum _ hq] at H
  simpa only [integral_const, probReal_univ, one_smul, hi, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using H

attribute [local instance] primeFact

namespace System

variable {n : ℕ} (A : System n)

/-- The profinite space of arithmetic parameters. -/
abbrev Params := ∀ p : Nat.Primes, (A p).plane.L

abbrev Residues (S : Finset Nat.Primes) (j : ℕ) :=
  ∀ p : S, ((A p.val).reduce j).L

def reduction (S : Finset Nat.Primes) (j : ℕ) : A.Params →+ A.Residues S j where
  toFun z p := (A p.val).plane.mapL (PadicInt.toZModPow j) (z p.val)
  map_zero' := by
    ext p i
    simp [Plane.mapL]
  map_add' x y := by
    ext p i
    simp [Plane.mapL]
    rfl

theorem reduction_surjective (S : Finset Nat.Primes) (j : ℕ) :
    Function.Surjective (A.reduction S j) := by
  intro y
  choose z hz using fun p : S => (A p.val).plane.mapL_surjective
    (PadicInt.toZModPow j) (ZMod.ringHom_surjective _) (y p)
  refine ⟨fun p => if h : p ∈ S then z ⟨p, h⟩ else 0, ?_⟩
  funext p
  change (A p.val).plane.mapL (PadicInt.toZModPow j)
    (if h : p.val ∈ S then z ⟨p.val, h⟩ else 0) = y p
  rw [dite_eq_left p.prop]
  exact hz p

def good (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ)
    (y : A.Residues S j) : Prop :=
  ∀ p : S, (A p.val).event j (k p.val) (y p)

theorem count_good (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ) :
    (∑ y, bit (A.good S j k y)) = ∏ p ∈ S, (A p).count j (k p) := by
  rw [Finset.prod_subtype S (p := fun p => p ∈ S) (fun p => Iff.rfl)]
  unfold LocalPlane.count
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [bit, Finset.prod_boole, good]

theorem card_residues (S : Finset Nat.Primes) (j : ℕ) :
    Fintype.card (A.Residues S j) = ∏ p ∈ S, Fintype.card ((A p).reduce j).L := by
  rw [Finset.prod_subtype S (p := fun p => p ∈ S) (fun p => Iff.rfl)]
  exact Fintype.card_pi

/-- The simultaneous congruences in the pair measure. -/
def zeros (S : Finset Nat.Primes) (j : ℕ) : Set A.Params :=
  ⋂ p : S, {z | PadicInt.toZModPow j (2 * Q (z p.val)) = 0}

theorem zeros_closed (S : Finset Nat.Primes) (j : ℕ) : IsClosed (A.zeros S j) := by
  apply isClosed_iInter
  intro p
  have h : Continuous (fun z : A.Params => (z p.val).val) :=
    continuous_subtype_val.comp (continuous_apply p.val)
  simp_rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact isClosed_le ((continuous_const.mul (h.dotProduct h)).norm) continuous_const

theorem good_zeros {S : Finset Nat.Primes} {j : ℕ} {k : Nat.Primes → ℕ} (x : A.Params)
    (hx : A.good S j k (A.reduction S j x)) : x ∈ A.zeros S j := by
  apply Set.mem_iInter.mpr
  intro p
  change PadicInt.toZModPow j (2 * Q (x p.val)) = 0
  rw [map_mul, map_ofNat, Q, RingHom.map_dotProduct]
  exact (hx p).2

variable [MeasurableSpace A.Params] [BorelSpace A.Params]
    (μ : Measure A.Params) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

def incidence (S : Finset Nat.Primes) (j : ℕ) : Measure A.Params :=
  (∏ p ∈ S, ((p.val ^ j : ℕ) : ℝ≥0)) • μ.restrict (A.zeros S j)

instance finite_incidence (S : Finset Nat.Primes) (j : ℕ) :
    IsFiniteMeasure (A.incidence μ S j) := by
  unfold incidence
  infer_instance

theorem weight_le_mass (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ)
    {U : Set A.Params} (hU : IsOpen U)
    (hsub : ∀ x, A.good S j k (A.reduction S j x) → x ∈ U) :
    (∏ p ∈ S, (A p).weight j (k p)) ≤ (A.incidence μ S j).real U := by
  have hm := measure_lower_of_quotient μ (A.reduction S j) (A.reduction_surjective S j)
    (hU.measurableSet.inter (A.zeros_closed S j).measurableSet)
    (A.good S j k) (fun x hx => ⟨hsub x hx, A.good_zeros x hx⟩)
  rw [count_good, card_residues, Nat.cast_prod, Nat.cast_prod] at hm
  have hp : 0 < ∏ p ∈ S, (Fintype.card ((A p).reduce j).L : ℝ) :=
    Finset.prod_pos fun p _ => by positivity
  unfold incidence LocalPlane.weight
  rw [measureReal_nnreal_smul_apply, measureReal_restrict_apply hU.measurableSet,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, mul_div_assoc, NNReal.coe_prod]
  simp only [NNReal.coe_natCast]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun p _ => by positivity)
  rw [div_le_iff₀ hp, mul_comm]
  exact hm

end System
end FiniteBorsuk.RealTransfer
