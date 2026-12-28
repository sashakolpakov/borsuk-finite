import PointCount.Occurrences

/-!
Factorial moments and upper tails for sampling without replacement.

`layer u r` samples positions in an ambient list. When `u` has no repetitions,
each size-r subset occurs once, in the ambient order. A predicate marks the
successful positions. All the bounds below count samples with multiplicity
and use natural-number arithmetic throughout.
-/

namespace PointCount
open BooleanCount

variable {α : Type}

private theorem sum_map_plus (u : List α) (f g : α → Nat) :
    (u.map (fun x => f x + g x)).sum = (u.map f).sum + (u.map g).sum := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem choose_above {n l : Nat} (h : n < l) : choose n l = 0 := by
  induction n generalizing l with
  | zero => cases l with
    | zero => omega
    | succ => rfl
  | succ n ih => cases l with
    | zero => omega
    | succ l => rw [choose, ih (by omega), ih (by omega)]

/-- Adding a single unmarked point splits the samples containing any fixed
l-set of marked points according to whether they take the new point. -/
private theorem old_marks (n c r l : Nat) (hc : c ≤ n) :
    choose c l * coefficient n (r+1) l + choose c l * coefficient n r l =
      choose c l * coefficient (n+1) (r+1) l := by
  rw [← Nat.mul_add]
  by_cases hl : l ≤ n
  · apply congrArg (choose c l * ·)
    unfold coefficient
    by_cases h : l ≤ r
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left (by omega),
          show n + 1 - l = n - l + 1 by omega, show r + 1 - l = r - l + 1 by omega,
          choose]
    · by_cases he : l = r+1
      · subst l
        simp [choose]
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega)]
  · rw [choose_above (show c < l by omega), Nat.zero_mul, Nat.zero_mul]

/-- Exact sum of the binomial moments of the success count over the entire
layer. Both sides count samples together with l distinguished successes. -/
theorem binomial_moment (u : List α) (p : α → Bool) (r l : Nat) :
    ((layer u r).map (fun s => choose (s.countP p) l)).sum =
      choose (u.countP p) l * coefficient u.length r l := by
  induction u generalizing r l with
  | nil => cases r <;> cases l <;> simp [layer, choose, coefficient]
  | cons x u ih =>
    cases l with
    | zero => simp [choose, coefficient, List.map_const', List.sum_replicate_nat, layer_length]
    | succ l =>
      cases r with
      | zero => simp [layer, coefficient, choose]
      | succ r =>
        have old := old_marks u.length (u.countP p) r (l+1) List.countP_le_length
        rw [layer, List.map_append, List.sum_append, List.map_map, List.length_cons]
        cases hx : p x with
        | false =>
          simp only [Function.comp_def, List.countP_cons, hx, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero, ih]
          exact old
        | true =>
          have shift : coefficient (u.length+1) (r+1) (l+1) =
              coefficient u.length r l := by simp [coefficient]
          simp only [Function.comp_def, List.countP_cons, hx, ↓reduceIte, choose,
            sum_map_plus, ih]
          rw [← Nat.add_assoc, old, Nat.add_mul, shift]

private theorem sum_falling (samples : List (List α)) (p : α → Bool) (l : Nat) :
    (samples.map (fun s => falling (s.countP p) l)).sum =
      fact l * (samples.map (fun s => choose (s.countP p) l)).sum := by
  induction samples with
  | nil => simp
  | cons s samples ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add, ih,
      factorial_choose]

/-- Ordered distinguished successes replace the binomial coefficient by
a falling factorial. The factor on the right counts the remaining choices. -/
theorem factorial_moment (u : List α) (p : α → Bool) (r l : Nat) :
    ((layer u r).map (fun s => falling (s.countP p) l)).sum =
      falling (u.countP p) l * coefficient u.length r l := by
  rw [sum_falling, binomial_moment, ← Nat.mul_assoc, factorial_choose]

theorem falling_le_pow (c l : Nat) : falling c l ≤ c^l := by
  induction l generalizing c with
  | zero => simp [falling]
  | succ l ih =>
    cases c with
    | zero => simp [falling]
    | succ c =>
      rw [falling, Nat.pow_succ, Nat.mul_comm ((c+1)^l)]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (ih _) (Nat.pow_le_pow_left (by omega) _))

theorem pow_le_falling {c k l : Nat} (hk : k ≤ c) (hl : l ≤ k) :
    (k-l)^l ≤ falling c l := by
  induction l generalizing c k with
  | zero => simp [falling]
  | succ l ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases k with
      | zero => omega
      | succ k =>
        rw [falling, Nat.succ_sub_succ_eq_sub, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul (by omega) (ih (by omega) (by omega))

/-- Factorial-moment analogue of Markov's inequality, prior to summing over
the fixed-size layer. -/
private theorem marked_samples (samples : List (List α)) (p : α → Bool)
    (k l : Nat) (hl : l ≤ k) :
    samples.countP (fun s => decide (k ≤ s.countP p)) * (k-l)^l ≤
      (samples.map (fun s => falling (s.countP p) l)).sum := by
  induction samples with
  | nil => simp
  | cons s samples ih =>
    rw [List.countP_cons, Nat.add_mul, List.map_cons, List.sum_cons, Nat.add_comm]
    apply Nat.add_le_add _ ih
    by_cases hk : k ≤ s.countP p
    · rw [ite_eq_left (decide_eq_true hk), Nat.one_mul]
      exact pow_le_falling hk hl
    · simp [hk]

/-- Uniform size-r sampling without replacement. After division by the
layer size and by the power on the left (when positive), this gives
`Pr[X ≥ k] ≤ (r |C| / ((k-l) |u|)) ^ l` for `X = |s ∩ C|`.
No assumption of independence of the sampled positions is needed. -/
theorem upper_tail (u : List α) (p : α → Bool) (r k l : Nat)
    (_hu : u.Nodup) (hr : r ≤ u.length) (hl : l ≤ k) :
    (layer u r).countP (fun s => decide (k ≤ s.countP p)) * ((k-l)*u.length)^l ≤
      choose u.length r * (r * u.countP p)^l := by
  rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_pow]
  calc
    _ ≤ ((layer u r).map (fun s => falling (s.countP p) l)).sum * u.length^l :=
      Nat.mul_le_mul_right _ (marked_samples _ _ _ _ hl)
    _ = falling (u.countP p) l * (coefficient u.length r l * u.length^l) := by
      rw [factorial_moment, Nat.mul_assoc]
    _ ≤ (u.countP p)^l * (r^l * choose u.length r) :=
      Nat.mul_le_mul (falling_le_pow _ _) (support_bound _ _ _ hr)
    _ = _ := by ac_rfl

end PointCount
