import Std

/-!
The finite telescoping argument of the sixteen-truncation lemma.
The hypotheses on the integrals, one-step estimates and error bounds come
from the volume estimates in the paper. The algebra works over any
linearly ordered field, including the reals.
-/

namespace Truncation
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Read backwards from the final threshold 1. One step sends x to
0.502 x + (1 − 0.502) 10⁻⁶. -/
def threshold : Nat → R
  | 0 => 1
  | n + 1 => (502000000 * threshold n + 498) / 1000000000

def c (i : Nat) : R := threshold (16 - i)

theorem initial_threshold : (c 0 : R) < 17266 / 1000000000 := by
  change (threshold 16 : R) < _
  simp only [threshold]
  grind

private theorem floor_bound (i : Nat) : (1 : R) / 1000000 ≤ threshold i := by
  induction i with
  | zero => rw [threshold]; grind
  | succ i ih => rw [threshold]; grind

theorem increasing (i : Nat) (hi : i < 16) : (c i : R) ≤ c (i+1) := by
  unfold c
  rw [show 16 - i = (16 - (i + 1)) + 1 by omega, threshold]
  have := floor_bound (R := R) (16 - (i+1))
  grind

/-- The cap fraction is determined by 1 − α = 177/(128 √2). -/
theorem cap_bound (a : R) (low : a ≤ 1) (ha : 2 * (128 * (1-a))^2 = 177^2) :
    10^9 * a < 22203905 := by
  apply Classical.byContradiction
  intro h
  have u : 0 ≤ 977796095 - 10^9 * (1-a) := by grind
  have v : 0 ≤ 977796095 + 10^9 * (1-a) := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right u v
  have id : 32768 * ((977796095 - 10^9 * (1-a)) * (977796095 + 10^9 * (1-a))) =
      32768 * 977796095^2 - 177^2 * (10^9)^2 := by grind
  grind

/-- Sum the errors on scales 0, ..., n − 1. -/
def errors (e : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => errors e n + e n

private theorem next_bound (i : Nat) :
    (c (i+1) : R) ≤ 2 * c i := by
  by_cases hi : i < 16
  · unfold c
    rw [show 16 - i = (16 - (i+1)) + 1 by omega, threshold]
    have := floor_bound (R := R) (16 - (i+1))
    grind
  · unfold c
    rw [show 16 - i = 0 by omega, show 16 - (i+1) = 0 by omega, threshold]
    grind

/-- A geometric majorant for all errors from the current scale onward. -/
private def budget (r d : Nat → R) (i : Nat) : R :=
  c (i+1) * ((3500 / 3) * (1001 / 1000) * r i + (57 / 10000) * d i)

private theorem budget_step (r d e : Nat → R) (i : Nat)
    (hr : 0 ≤ r (i+1)) (hd : 0 ≤ d (i+1))
    (ratio : 2002 * r (i+1) ≤ r i) (third : 3 * d (i+1) = d i)
    (err : e i ≤ c (i+1) * ((3500 / 3) * r i + (19 / 10000) * d i)) :
    budget r d (i+1) + e i ≤ budget r d i := by
  let b (j : Nat) := (3500 / 3) * (1001 / 1000) * r j + (57 / 10000) * d j
  let a := (3500 / 3) * r i + (19 / 10000) * d i
  have pos : 0 ≤ b (i+1) := by unfold b; grind
  have cp : (0 : R) ≤ c (i+1) := by
    unfold c
    have := floor_bound (R := R) (16 - (i+1))
    grind
  have calc1 : 2 * b (i+1) + a ≤ b i := by unfold a b; grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (next_bound (R := R) (i+1)) pos
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left calc1 cp
  have eq : c (i+1) * (2 * b (i+1) + a) = (2 * c (i+1)) * b (i+1) + c (i+1) * a := by grind
  rw [eq] at h2
  change e i ≤ c (i+1) * a at err
  change c (i+1+1) * b (i+1) + e i ≤ c (i+1) * b i
  grind

/-- The paper takes dᵢ = 3⁻ⁱ. The prescribed scales shrink much faster
than the factor of 2002 needed here. -/
theorem error_sum (r d e : Nat → R) (r0 : r 0 = 1 / 100000) (d0 : d 0 = 1)
    (hr : ∀ i ≤ 16, 0 ≤ r i) (hd : ∀ i ≤ 16, 0 ≤ d i)
    (ratio : ∀ i < 16, 2002 * r (i+1) ≤ r i)
    (third : ∀ i < 16, 3 * d (i+1) = d i)
    (err : ∀ i < 16, e i ≤ c (i+1) * ((3500 / 3) * r i + (19 / 10000) * d i)) :
    errors e 16 ≤ 65 / 100000000 := by
  have first : (c 1 : R) ≤ 34 / 1000000 := by
    change (threshold 15 : R) ≤ _
    simp only [threshold]
    grind
  have start : budget r d 0 ≤ 65 / 100000000 := by
    unfold budget
    rw [r0, d0]
    grind
  have bound (n : Nat) (hn : n ≤ 16) : errors e n + budget r d n ≤ 65 / 100000000 := by
    induction n with
    | zero => rw [errors]; grind
    | succ i ih =>
      have last := ih (by omega)
      have step := budget_step r d e i (hr _ hn) (hd _ hn) (ratio i hn)
        (third i hn) (err i hn)
      rw [errors]
      grind
  have last := bound 16 (by decide)
  have cp : (c 17 : R) = 1 := rfl
  have rpos := hr 16 (by decide)
  have dpos := hd 16 (by decide)
  unfold budget at last
  rw [cp] at last
  grind

private theorem telescope (F G e : Nat → R) (b : R)
    (step : ∀ i < 16, F (i+1) ≤ F i + (c (i+1) - c i) * G i + e i)
    (small : ∀ i < 16, G i ≤ b)
    (n : Nat) (hn : n ≤ 16) :
    F n ≤ F 0 + (c n - c 0) * b + errors e n := by
  induction n with
  | zero => rw [errors]; grind
  | succ n ih =>
    have lt : n < 16 := hn
    have prev := ih (by omega)
    have cur := step n lt
    have inc := increasing (R := R) n lt
    have hj := OrderedRing.mul_le_mul_of_nonneg_left (small n lt)
      (show (0 : R) ≤ c (n+1) - c n by grind)
    have eq : (c (n+1) - c 0) * b = (c n - c 0) * b + (c (n+1) - c n) * b := by grind
    rw [errors]
    grind

/-- Some scale has more than α + 2·10⁻⁷ good centers in normalized volume. -/
theorem good_scale (F G e : Nat → R) (a : R)
    (cap_le : a ≤ 1) (cap_eq : 2 * (128 * (1-a))^2 = 177^2)
    (initial : F 0 ≤ c 0 * (1 + 35 / 3000))
    (final : 1 / 45 - 2 / 10000000 ≤ F 16)
    (step : ∀ i < 16, F (i+1) ≤ F i + (c (i+1) - c i) * G i + e i)
    (total : errors e 16 ≤ 65 / 100000000) :
    ∃ i < 16, a + 2 / 10000000 < G i := by
  apply Classical.byContradiction
  intro bad
  have cap := cap_bound a cap_le cap_eq
  have small : ∀ i < 16, G i ≤ 22204105 / 1000000000 := by
    intro i hi
    have h : ¬ a + 2 / 10000000 < G i := fun gt => bad ⟨i, hi, gt⟩
    grind
  have telescoped := telescope F G e _ step small 16 (by decide)
  have last : (c 16 : R) = 1 := rfl
  have first := initial_threshold (R := R)
  rw [last] at telescoped
  grind

end Truncation
