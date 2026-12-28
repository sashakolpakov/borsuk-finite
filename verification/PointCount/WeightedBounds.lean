import Std

/-!
Numerical estimates for the weighted perpendicularity argument.
A polynomial tangent bound replaces the eighth root in the final estimate.
-/

namespace PointCount.WeightedBounds
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- The tangent to the eighth power at 1/53. For y = 53x, the difference
y⁸ + 7 − 8y is (y⁴−1)² + 2(y²−1)² + 4(y−1)². -/
theorem tangent (x : K) : 8 * 53 * x ≤ 7 + 53^8 * x^8 := by
  have h₁ : 0 ≤ (53*x - 1)^2 := OrderedRing.sq_nonneg
  have h₂ : 0 ≤ ((53*x)^2 - 1)^2 := OrderedRing.sq_nonneg
  have h₄ : 0 ≤ ((53*x)^4 - 1)^2 := OrderedRing.sq_nonneg
  grind

variable {α : Type}

private theorem tangent_sum (u : List α) (h : α → K) :
    8 * 53 * (u.map h).sum ≤
      7 * (u.length : K) + 53^8 * (u.map (fun i => (h i)^8)).sum := by
  induction u with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero]; grind
  | cons i u ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ]
    have step := tangent (h i)
    grind

theorem sum_bound {u : List α} {h : α → K}
    (n : u.length ≤ 62000000000000)
    (hs : (u.map (fun i => (h i)^8)).sum ≤ 1) :
    (u.map h).sum ≤ 1170423798141 := by
  have le : (u.length : K) ≤ ↑(62000000000000 : Nat) :=
    OrderedRing.natCast_le_natCast_of_le _ _ n
  have t := tangent_sum u h
  grind

private theorem h_nonneg {u : List α} {h : α → K} (hn : ∀ i ∈ u, 0 ≤ h i) :
    0 ≤ (u.map h).sum := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.map_cons, List.sum_cons]
    have hi := hn i (by simp)
    have ht := ih (fun j hj => hn j (List.mem_cons_of_mem i hj))
    grind

/-- On at most 62 trillion lines the expected surviving weight exceeds
1/45 under the three stated numerical probability estimates. -/
theorem estimate {u : List α} {h : α → K} {A B C : K}
    (n : u.length ≤ 62000000000000) (hn : ∀ i ∈ u, 0 ≤ h i)
    (hs : (u.map (fun i => (h i)^8)).sum ≤ 1)
    (ha : 222280834 / 10^10 < A) (hb : B < 8741 / 10^21)
    (hc : C < 735 / 10^9) :
    1 / 45 < A - C - B / 2 * (u.map h).sum := by
  have le := sum_bound n hs
  have cap := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hb) (h_nonneg hn)
  grind

/-! ## The three probability estimates -/

def t : K := 3999 / 8000
def r : K := 1 - 2 * t

/-- The score and deletion estimates with their square roots eliminated.
The hypotheses are the squared equality for A and squared upper bounds
for B and C from the spherical density calculation. -/
structure Squared (A B C pi : K) : Prop where
  score : (1-A)^2 = (35/16)^2 * t * (1-t + 3*t^2/5 - t^3/7)^2
  joint : (9*pi*t*B)^2 ≤ 4 * r^9
  deletion : 9*pi^2*t*C^2 ≤ 49 * (1-t)^5 * r^3

private theorem strict_root {x a : K} (ha : 0 < a) (h : x^2 < a^2) :
    x < a := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_nonneg (show 0 ≤ x-a by grind) (show 0 ≤ x+a by grind)
  grind

theorem score_bound {A : K}
    (h : (1-A)^2 = (35/16)^2 * t * (1-t + 3*t^2/5 - t^3/7)^2) :
    222280834 / 10^10 < A := by
  unfold t at h
  replace h := Std.le_of_eq h
  have lt : 1 - A < 1 - 222280834 / 10^10 := strict_root (by grind) (by grind)
  clear h
  grind

private theorem pi_square {pi : K} (hpi : 31415 / 10000 ≤ pi) :
    (31415 / 10000)^2 ≤ pi^2 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ pi - 31415 / 10000 by grind)
    (show 0 ≤ pi + 31415 / 10000 by grind)
  grind

theorem joint_bound {pi B : K} (hpi : 31415 / 10000 ≤ pi)
    (h : (9*pi*t*B)^2 ≤ 4 * r^9) : B < 8741 / 10^21 := by
  have sq : 0 ≤ B^2 := OrderedRing.sq_nonneg
  have lower := OrderedRing.mul_le_mul_of_nonneg_right (pi_square hpi) sq
  unfold r t at h
  exact strict_root (by grind) (by grind)

theorem deletion_bound {pi C : K} (hpi : 31415 / 10000 ≤ pi)
    (h : 9*pi^2*t*C^2 ≤ 49 * (1-t)^5 * r^3) : C < 735 / 10^9 := by
  have sq : 0 ≤ C^2 := OrderedRing.sq_nonneg
  have lower := OrderedRing.mul_le_mul_of_nonneg_right (pi_square hpi) sq
  unfold r t at h
  exact strict_root (by grind) (by grind)

theorem numeric {pi A B C : K} (hpi : 31415 / 10000 ≤ pi) (h : Squared A B C pi) :
    222280834 / 10^10 < A ∧ B < 8741 / 10^21 ∧ C < 735 / 10^9 :=
  ⟨score_bound h.score, joint_bound hpi h.joint, deletion_bound hpi h.deletion⟩

theorem estimate_squared {u : List α} {h : α → K} {pi A B C : K}
    (n : u.length ≤ 62000000000000) (hn : ∀ i ∈ u, 0 ≤ h i)
    (hs : (u.map (fun i => (h i)^8)).sum ≤ 1)
    (hpi : 31415 / 10000 ≤ pi) (bounds : Squared A B C pi) :
    1 / 45 < A - C - B / 2 * (u.map h).sum := by
  obtain ⟨ha,hb,hc⟩ := numeric hpi bounds
  exact estimate n hn hs ha hb hc

end PointCount.WeightedBounds
