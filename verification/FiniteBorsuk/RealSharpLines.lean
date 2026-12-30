module

public import FiniteBorsuk.RealSharpThinning
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Independence ratios of finite sets of rational lines

A finite set of lines is presented by one nonzero integer vector on
each line. Projective separation is stated with real scalars.
-/

@[expose] public noncomputable section
open scoped Classical

namespace FiniteBorsuk.RealSharp
variable {n : ℕ}

/-- Integer dot product of representatives. -/
def dot (x y : IV n) : ℤ := ∑ i, x i * y i

def independent (s : Finset (IV n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dot x y ≠ 0

def indNumber (s : Finset (IV n)) : ℕ :=
  (s.powerset.filter independent).sup Finset.card

theorem card_le_indNumber {s t : Finset (IV n)} (h : t ⊆ s)
    (hi : independent t) : t.card ≤ indNumber s :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,hi⟩)

theorem indNumber_le {s : Finset (IV n)} {k : ℕ} :
    indNumber s ≤ k ↔ ∀ t ⊆ s, independent t → t.card ≤ k := by
  simp only [indNumber, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_powerset,
    and_imp]

theorem indNumber_mono {s t : Finset (IV n)} (h : t ⊆ s) : indNumber t ≤ indNumber s :=
  indNumber_le.mpr fun _ ht hi => card_le_indNumber (ht.trans h) hi

theorem indNumber_achieved (s : Finset (IV n)) :
    ∃ t ⊆ s, independent t ∧ indNumber s = t.card := by
  have hn : (s.powerset.filter independent).Nonempty :=
    ⟨∅, by simp [independent]⟩
  obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  obtain ⟨ts,hi⟩ := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_powerset.mp ts,hi,he⟩

def representatives (s : Finset (IV n)) : Prop :=
  s.Nonempty ∧ (∀ x ∈ s, x ≠ 0) ∧
    ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, (∀ i, (x i : ℝ) = t * y i) → x = y

def ratio (s : Finset (IV n)) : ℝ := (indNumber s : ℝ) / s.card

def ratios (n : ℕ) : Set ℝ :=
  {z | ∃ s : Finset (IV n), representatives s ∧ z = ratio s}

theorem ratios_nonempty (n : ℕ) [NeZero n] : (ratios n).Nonempty := by
  let x : IV n := fun _ => 1
  have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  exact ⟨_,{x},by simp [representatives,hx],rfl⟩

theorem ratio_nonneg (s : Finset (IV n)) : 0 ≤ ratio s := by
  unfold ratio
  positivity

/-- A real proportionality between two integer vectors, the second
nonzero, can be cleared with integer multipliers. -/
theorem clear_scalar {x y : IV n} (hy : y ≠ 0) {t : ℝ}
    (he : ∀ i, (x i : ℝ) = t * y i) :
    ∃ a b : ℤ, a ≠ 0 ∧ ∀ i, a * x i = b * y i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  refine ⟨y j,x j,hj, fun i => ?_⟩
  have h : (y j : ℝ) * x i = (x j : ℝ) * y i := by
    rw [he i, he j]
    ring
  exact_mod_cast h

theorem primitive_representatives {s : Finset (IV n)}
    (nz : ∀ x ∈ s, x ≠ 0) (sign : ∀ x ∈ s, ∀ y ∈ s, x ≠ -y)
    (hn : (primitive s).Nonempty) : representatives (primitive s) := by
  refine ⟨hn,fun x hx => nz _ (Finset.mem_filter.mp hx).1,?_⟩
  intro x hx y hy t he
  obtain ⟨xs,px⟩ := Finset.mem_filter.mp hx
  obtain ⟨ys,py⟩ := Finset.mem_filter.mp hy
  obtain ⟨a,b,ha,eq⟩ := clear_scalar (nz y ys) he
  exact primitive_unique px py (sign x xs y ys) ha eq

/-- It suffices for an integer sample to have proportion at most d,
with a smaller deletion error than the available gap to u. -/
theorem primitive_ratio {s : Finset (IV n)}
    (nz : ∀ x ∈ s, x ≠ 0) (sign : ∀ x ∈ s, ∀ y ∈ s, x ≠ -y)
    {d u : ℝ} (hu : 0 < u)
    (hi : (indNumber s : ℝ) ≤ d * s.card)
    (hloss : u * ((s.card : ℝ) - (primitive s).card) < (u-d) * s.card) :
    ∃ z ∈ ratios n, z < u := by
  have hmono : indNumber (primitive s) ≤ indNumber s :=
    indNumber_mono (Finset.filter_subset _ _)
  have ht : (indNumber (primitive s) : ℝ) < u * (primitive s).card := by
    have hm : (indNumber (primitive s) : ℝ) ≤ indNumber s := by exact_mod_cast hmono
    linarith
  have hp : (0 : ℝ) < (primitive s).card := by
    apply pos_of_mul_pos_right _ hu.le
    exact (Nat.cast_nonneg _).trans_lt ht
  have hn := Finset.card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨_,⟨_,primitive_representatives nz sign hn,rfl⟩,(div_lt_iff₀ hp).mpr ht⟩

end FiniteBorsuk.RealSharp
