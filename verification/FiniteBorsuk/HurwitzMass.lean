module

public import FiniteBorsuk.HurwitzProfinite
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Restricted quaternionic counts over a finite set of primes

The restricted incidence test is evaluated against the identity in
the parameter group. At each place the count equals a column sum,
so the global mass is a product of the local normalized weights.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open MeasureTheory
open FiniteBorsuk.RealTransfer (bit)
open scoped Quaternion Classical

attribute [local instance] primeFact

/-- A measurable set containing all the preimages of the selected
residues has at least the corresponding uniform probability. -/
theorem measure_lower_of_quotient {G V : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Group V] [Fintype V]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (f : G →* V) (hf : Function.Surjective f)
    {U : Set G} (hU : MeasurableSet U) (E : V → Prop) (he : ∀ x, E (f x) → x ∈ U) :
    (∑ t, bit (E t) : ℕ) ≤ (Fintype.card V : ℝ) * μ.real U := by
  choose lift hlift using hf
  let g : G → ℝ := U.indicator 1
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hU
  let q (t : V) (x : G) := g (lift t * x)
  have hq (t : V) (_ : t ∈ Finset.univ) : Integrable (q t) μ :=
    (measurePreserving_mul_left μ (lift t)).integrable_comp_of_integrable hg
  have upper (x : G) : ((∑ t, bit (E t) : ℕ) : ℝ) ≤ ∑ t, q t x := by
    rw [← Equiv.sum_comp (Equiv.mulRight (f x)) (fun t => bit (E t)), Nat.cast_sum]
    apply Finset.sum_le_sum
    intro t _
    change ((bit (E (t * f x))) : ℝ) ≤ g (lift t * x)
    by_cases h : E (t * f x)
    · have h' := he (lift t * x) (by rw [map_mul, hlift]; exact h)
      simp [g, bit, h, h']
    · simp only [bit, h, ite_false, Nat.cast_zero, g, Set.indicator_apply, Pi.one_apply]
      split <;> norm_num
  have hi (t : V) : ∫ x, q t x ∂μ = μ.real U :=
    (integral_mul_left_eq_self g (lift t)).trans (integral_indicator_one hU)
  have H := integral_mono (integrable_const _) (integrable_finsetSum _ hq) upper
  rw [integral_finsetSum _ hq] at H
  simpa only [integral_const, probReal_univ, one_smul, hi, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using H


variable (A : System)

abbrev Residues (S : Finset Nat.Primes) (j : ℕ) :=
  ∀ p : S, (A p.val).Fiber j

def good (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ)
    (y : A.Residues S j) : Prop :=
  ∀ p : S, Near (lowerMap p.val.val j (k p.val))
    ((p.val.val^(k p.val) : ℕ) : ZMod (p.val.val^j))
    (Heis.equiv (y p)) (Heis.equiv (1 : (A p.val).Fiber j))

def localColumn (p : Nat.Primes) (j k : ℕ) (x : (A p).Fiber j) : ℕ :=
  (A p).incidence j k (Heis.equiv x) (Heis.equiv (1 : (A p).Fiber j))

theorem count_good (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ) :
    (∑ y, bit (A.good S j k y)) = ∏ p ∈ S, ∑ x, A.localColumn p j (k p) x := by
  rw [Finset.prod_subtype S (p := fun p => p ∈ S) (fun p => Iff.rfl)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [localColumn, IntegralFrame.incidence, nearKernel, bit, Finset.prod_boole, good]

theorem card_residues (S : Finset Nat.Primes) (j : ℕ) :
    Fintype.card (A.Residues S j) = ∏ p ∈ S, Fintype.card ((A p).Fiber j) := by
  rw [Finset.prod_subtype S (p := fun p => p ∈ S) (fun p => Iff.rfl)]
  exact Fintype.card_pi

theorem nearMass_eq (p : Nat.Primes) (j k : ℕ) :
    (A p).nearMass j k =
      ((p.val^j : ℕ) : ℝ)^4 * ((∑ x, A.localColumn p j k x : ℕ) : ℝ) /
        Fintype.card ((A p).Fiber j) := by
  let e : (A p).Fiber j ≃ (A p).Triple j := Heis.equiv
  have he : (∑ x, A.localColumn p j k x : ℕ) =
      ∑ z, (A p).incidence j k z (e 1) :=
    e.sum_comp (fun z => (A p).incidence j k z (e 1))
  rw [he, Fintype.card_congr e, (A p).col_mass j k (e 1)]

theorem prod_weight (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ) :
    (∏ p ∈ S, (A p).nearMass j (k p)) =
      (∏ p ∈ S, ((p.val^j : ℕ) : ℝ)^4) * ((∑ y, bit (A.good S j k y) : ℕ) : ℝ) /
        Fintype.card (A.Residues S j) := by
  simp_rw [A.nearMass_eq]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, A.count_good, A.card_residues,
    Nat.cast_prod, Nat.cast_prod]

end FiniteBorsuk.Hurwitz.Chart.Local.System
