module

public import FiniteBorsuk.HurwitzImagUnits
public import FiniteBorsuk.HurwitzEuler
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# A uniform incidence bound for the full rank-five quaternionic chart

At precision p^j the normalization is p^(4j) for the four equations.
The imaginary coordinates cancel three powers of p^j. Agreement of
the unit parameters modulo p^k costs at most p^(4k), independently
of j. The resulting restricted kernel has constant row and column
mass and is supported on pairs of congruent chart points.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local

open FiniteBorsuk.RealTransfer (bit factor loss binaryPrime)
open scoped Quaternion Classical

variable {n j k p : ℕ}

def lowerMap (p j k : ℕ) : ZMod (p^j) →+* ZMod (p ^ min k j) :=
  ZMod.castHom (pow_dvd_pow p (min_le_right k j)) _

theorem lowerMap_zero (p j k : ℕ) :
    lowerMap p j k ((p^k : ℕ) : ZMod (p^j)) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero_iff]
  exact pow_dvd_pow p (min_le_left k j)

section Kernel

variable {u v : Fin n → ℍ[ZMod (p^j)]}

/-- The kernel is restricted to a neighborhood of the diagonal at depth k. -/
def nearKernel (k : ℕ) (x y : Params u v) : ℕ :=
  bit (Near (lowerMap p j k) ((p^k : ℕ) : ZMod (p^j)) x y)

theorem nearKernel_support (h : Hyperbolic u v) {x y : Params u v}
    (hxy : nearKernel k x y ≠ 0) :
    form (point x) (point y) = 0 ∧
    quatMap (lowerMap p j k) ∘ point x = quatMap (lowerMap p j k) ∘ point y := by
  have hh : Near (lowerMap p j k) ((p^k : ℕ) : ZMod (p^j)) x y := by
    by_contra he
    exact hxy (ite_eq_right he)
  exact ⟨hh.2.2, hh.congr h (lowerMap_zero _ _ _)⟩

/-- The coarser level can be written with the prescribed exponent
when k ≤ j. -/
theorem nearKernel_congr (h : Hyperbolic u v) (hk : k ≤ j)
    {x y : Params u v} (hxy : nearKernel k x y ≠ 0) :
    quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point x =
      quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point y := by
  have aux (m : ℕ) (hm : m ≤ j) (eq : m = k)
      (hc : quatMap (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p^m))) ∘ point x =
        quatMap (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p^m))) ∘ point y) :
      quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point x =
        quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point y := by
    subst m
    exact hc
  exact aux (min k j) (min_le_right _ _) (min_eq_left hk) (nearKernel_support h hxy).2

variable [hp : Fact p.Prime] [Fintype (middle u v)] [Fintype ℍ[ZMod (p^j)]ˣ]

def nearWeight (u v : Fin n → ℍ[ZMod (p^j)]) [Fintype (middle u v)] (k : ℕ) : ℝ :=
  ((p^j : ℕ) : ℝ)^4 * nearCount (lowerMap p j k) ((p^k : ℕ) : ZMod (p^j)) u v /
    Fintype.card (Params u v)

theorem near_weight_row (h : Hyperbolic u v) (k : ℕ) (x : Params u v) :
    ((p^j : ℕ) : ℝ)^4 * (∑ y : Params u v, nearKernel k x y : ℕ) /
      Fintype.card (Params u v) = nearWeight u v k := by
  unfold nearKernel nearWeight
  rw [near_count_row h]

theorem near_weight_col (h : Hyperbolic u v) (k : ℕ) (y : Params u v) :
    ((p^j : ℕ) : ℝ)^4 * (∑ x : Params u v, nearKernel k x y : ℕ) /
      Fintype.card (Params u v) = nearWeight u v k := by
  unfold nearKernel nearWeight
  rw [near_count_col h]

theorem near_weight_eq (k : ℕ) :
    nearWeight u v k = localWeight u v k *
      (unitCount (lowerMap p j k) / (Fintype.card ℍ[ZMod (p^j)]ˣ : ℝ)) := by
  have hp' := hp.out.pos
  have hc : (0 : ℝ) < (Fintype.card (middle u v) : ℝ) := by positivity
  have hu : (0 : ℝ) < (Fintype.card ℍ[ZMod (p^j)]ˣ : ℝ) := by positivity
  rw [nearWeight, localWeight, show nearCount (lowerMap p j k)
    ((p^k : ℕ) : ZMod (p^j)) u v = unitCount (lowerMap p j k) * localCount u v k from rfl]
  unfold Params
  rw [Fintype.card_prod, Fintype.card_prod, Imag.card, ZMod.card]
  push_cast
  field_simp

theorem near_weight_lower (hj : 0 < j) (hk : k ≤ j)
    (ho : p ≠ 2 → Nonempty (Odd u v)) (he : p = 2 → Nonempty (Dyadic u v)) :
    factor p ≤ (loss (n*4) p k : ℝ) * ((p^k : ℕ) : ℝ)^4 * nearWeight u v k := by
  have hue := unit_count_lower (lowerMap p j k)
  rw [ZMod.card] at hue
  conv at hue => rhs; lhs; rw [min_eq_left hk]
  have hu : (0 : ℝ) < (Fintype.card ℍ[ZMod (p^j)]ˣ : ℝ) := by positivity
  have haux : (1 : ℝ) ≤ ((p^k : ℕ) : ℝ)^4 *
      (unitCount (lowerMap p j k) / (Fintype.card ℍ[ZMod (p^j)]ˣ : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hu, one_mul]
    exact_mod_cast hue
  have h0 : 0 ≤ (loss (n*4) p k : ℝ) * localWeight u v k := by
    unfold localWeight
    positivity
  rw [near_weight_eq]
  refine (weight_lower hj k ho he).trans ?_
  exact (le_mul_of_one_le_right h0 haux).trans_eq (by ring)

end Kernel

attribute [local instance] primeFact residues

namespace IntegralFrame

variable [Fact p.Prime]

abbrev Triple (A : IntegralFrame p) (j : ℕ) :=
  Params (reduced j A.u) (reduced j A.v)

instance tripleFintype (A : IntegralFrame p) (j : ℕ) : Fintype (A.Triple j) := by
  unfold Triple Params
  infer_instance

def incidence (A : IntegralFrame p) (j k : ℕ) (x y : A.Triple j) : ℕ := nearKernel k x y

def nearMass (A : IntegralFrame p) (j k : ℕ) : ℝ :=
  nearWeight (reduced j A.u) (reduced j A.v) k

theorem row_mass (A : IntegralFrame p) (j k : ℕ) (x : A.Triple j) :
    ((p^j : ℕ) : ℝ)^4 * (∑ y : A.Triple j, A.incidence j k x y : ℕ) /
      Fintype.card (A.Triple j) = A.nearMass j k :=
  near_weight_row (A.hyp j) k x

theorem col_mass (A : IntegralFrame p) (j k : ℕ) (y : A.Triple j) :
    ((p^j : ℕ) : ℝ)^4 * (∑ x : A.Triple j, A.incidence j k x y : ℕ) /
      Fintype.card (A.Triple j) = A.nearMass j k :=
  near_weight_col (A.hyp j) k y

theorem support (A : IntegralFrame p) (hk : k ≤ j) {x y : A.Triple j}
    (h : A.incidence j k x y ≠ 0) :
    form (point x) (point y) = 0 ∧
    quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point x =
      quatMap (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^k))) ∘ point y :=
  ⟨(nearKernel_support (k := k) (A.hyp j) h).1, nearKernel_congr (A.hyp j) hk h⟩

end IntegralFrame

/-- Every fixed neighborhood has a common strictly positive lower bound
for the products of the restricted row and column masses, independent
of the precision and the finite set of participating primes. -/
theorem uniform_near_mass (A : System) (K : Finset Nat.Primes) (h2 : binaryPrime ∈ K)
    (k : Nat.Primes → ℕ) (hk : ∀ p, p ∉ K → k p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 0 < j → (∀ p ∈ K, k p ≤ j) →
      ∀ S : Finset Nat.Primes, K ⊆ S → c ≤ ∏ p ∈ S, (A p).nearMass j (k p) := by
  apply product_bound (fun p j k => (A p).nearMass j k) 4 _ K h2 k hk
  intro p j k hj hjk
  exact near_weight_lower hj hjk ((A p).odd j) ((A p).even j)

end FiniteBorsuk.Hurwitz.Chart.Local
