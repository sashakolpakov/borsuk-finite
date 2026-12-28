import PointCount.Scales

/-!
The single-scale truncation inequality, summed over the real grid
cells and arithmetic prefixes. Inputs are integrals on one cell before
truncation, on good centers and on the bad centers' successful draws.
-/

namespace PointCount.Cells
open Lean.Grind Std Truncation Scales

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- All masses include the prefix weight and the real volume normalization.
The old contribution equals the minimum of raw and volume times cᵢ.
The new contribution integrates the local averages over eligible centers. -/
structure Cell (K : Type) where
  volume : K
  raw : K
  old : K
  good : K
  highBad : K
  refined : K

structure Bounds (i : Nat) (p : Cell K) : Prop where
  truncation : p.raw ≤ p.old ∨ c i * p.volume ≤ p.old
  good_nonneg : 0 ≤ p.good
  fubini : p.refined ≤ p.raw
  bad : p.highBad ≤ 502 / 1000 * (p.volume - p.good)
  split : p.refined ≤ c (i+1) * (p.good + p.highBad) +
    (p.volume - p.good - p.highBad) / 1000000

private theorem recurrence {i : Nat} (hi : i < 16) :
    (c i : K) = 502 / 1000 * c (i+1) + 498 / 1000000000 := by
  unfold c
  rw [show 16 - i = (16 - (i + 1)) + 1 by omega, threshold]
  grind

theorem local_step {i : Nat} (hi : i < 16) {p : Cell K} (h : Bounds i p) :
    p.refined ≤ p.old + (c (i+1) - c i) * p.good := by
  obtain ⟨cases, pos, raw, bad, split⟩ := h
  rcases cases with h | h
  · have inc := increasing (R := K) i hi
    have := OrderedRing.mul_nonneg (show (0 : K) ≤ c (i+1) - c i by grind) pos
    grind
  · have lo : (1 : K) / 1000000 ≤ c (i+1) := floor_bound _
    have bound := OrderedRing.mul_le_mul_of_nonneg_left bad
      (show (0 : K) ≤ c (i+1) - 1/1000000 by grind)
    rw [recurrence hi] at h ⊢
    grind

def total (f : Cell K → K) : List (Cell K) → K
  | [] => 0
  | x :: xs => f x + total f xs

theorem cell_sum {i : Nat} (hi : i < 16) (s : List (Cell K)) (ok : ∀ p ∈ s, Bounds i p) :
    total Cell.refined s ≤ total Cell.old s + (c (i+1) - c i) * total Cell.good s := by
  induction s with
  | nil => rw [total,total,total]; grind
  | cons p s ih =>
    have tail := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    have one := local_step hi (ok p (by simp))
    simp only [total]
    grind

def missed (i : Nat) : K :=
  c (i+1) * (3500 / 3 * r i + (18 / 10000) * d i * (1 + 3500 / 3 * r i))

private theorem mesh (i : Nat) : (r i : K) ≤ 1 / 100000 := by
  induction i with
  | zero => rw [r_initial]; exact le_refl _
  | succ i ih =>
    have := ratio (R := K) i
    grind

theorem missed_le (i : Nat) :
    (missed i : K) ≤ c (i+1) * ((3500/3) * r i + (19/10000) * d i) := by
  have lo : (1 : K) / 1000000 ≤ c (i+1) := floor_bound _
  have size := mesh (K := K) i
  have pos : 0 ≤ (d i : K) := Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg
  have := OrderedRing.mul_le_mul_of_nonneg_left size pos
  unfold missed
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (show (0 : K) ≤ c (i+1) by grind)
  grind

/-- Fubini and the boundary-strip inequality are inputs in each grid. -/
def GridStep (i : Nat) (before after good : K) : Prop :=
  ∃ s : List (Cell K), (∀ p ∈ s, Bounds i p) ∧ total Cell.old s ≤ before ∧
    total Cell.good s = good ∧ after ≤ total Cell.refined s + missed i

theorem GridStep.increment {i : Nat} (hi : i < 16) {before after good : K}
    (h : GridStep i before after good) :
    after ≤ before + (c (i+1) - c i) * good + missed i := by
  obtain ⟨s,ok,old,g,cover⟩ := h
  have := cell_sum hi s ok
  rw [← g]
  grind

end PointCount.Cells
