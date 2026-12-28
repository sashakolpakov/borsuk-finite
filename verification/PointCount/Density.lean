import PointCount.Sampling

/-!
From the manuscript's induced ordered-pair bound to the quantitative
tuple count. D denotes 1/ρ and a denotes 1/s. Inequalities have been
cleared of denominators, so all operations are in the natural numbers.
-/

namespace PointCount
open Selection BooleanCount Configuration Records Amplification

theorem power_pos (k : Nat) : 0 < pow10 k := Nat.pow_pos (by decide)

theorem power_le {j k : Nat} (le : j ≤ k) : pow10 j ≤ pow10 k :=
  Nat.pow_le_pow_right (by decide) le

private theorem division_budget {n r : Nat} (hr : 0 < r) (large : r * r ≤ n) :
    n < n / r * (r+1) := by
  have q := (Nat.le_div_iff_mul_le hr).mpr large
  have rem := Nat.mod_lt n hr
  have h := Nat.mod_add_div n r
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n/r)]
  omega

private theorem pivot_degree {n r E : Nat} (hr : 0 < r) (dense : n * n ≤ r * E) :
    n / r * n ≤ E := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [← Nat.mul_assoc, Nat.mul_comm r]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self n r)) dense

private theorem record_square (r : Nat) : pow10 r * pow10 r = pow10 (r+r) :=
  (Nat.pow_add 10 r r).symm

private theorem sample_size (r : Nat) : pow10 (40+r) = 10^40 * pow10 r :=
  Nat.pow_add 10 40 r

variable {α : Type} [DecidableEq α]

/-- A purely graph-theoretic input suffices. The record, its cover,
the max-degree condition and both sampling losses are all derived. -/
theorem dense_count {u : List α} (hu : u.Nodup) (v : α → Vector9)
    (lo : pow10 35500000 ≤ u.length) (hi : u.length < pow10 36000000)
    (upper : (bicliques u v).length ≤ pow10 400 * (pow10 4000000)^90)
    (dense : ∀ C : List α, C.Sublist u → cutoff u.length ≤ C.length →
      u.length * u.length ≤ pow10 15999960 * orderedPairs (orth v) C) :
    let m := pow10 16000000
    (tuples u v m).Nodup ∧
    (pow10 1000 - 1) * falling u.length m < pow10 1000 * (tuples u v m).length ∧
    (tuples u v m).length ≤ falling u.length m := by
  let r := pow10 15999960
  have hr := power_pos 15999960
  have sq : r * r ≤ u.length :=
    Nat.le_trans (Nat.le_of_eq (record_square _)) (Nat.le_trans (power_le (by decide)) lo)
  have hn := Nat.lt_of_lt_of_le (power_pos _) lo
  have pivots : MaxDegree (orth v) u (cutoff u.length) (u.length / r) :=
    maxDegree_of_pairs (orth v) (cutoff_pos hn)
      (fun C sub large => pivot_degree hr (dense C sub large))
  exact rational_count hu v _ lo (Nat.le_refl _) upper
    (covered hu v pivots (division_budget hr sq))
    (record_loss hu _ hn hi hr (sample_size 15999960) (Nat.le_trans (power_le (by decide)) lo))

/-- A density lower bound after clearing the denominator in (19). -/
def EdgeEstimate (N D E : Nat) : Prop :=
  ∃ R a : Nat, R ≤ pow10 72000 ∧ a ≤ pow10 950000 ∧
    N^16 ≤ pow10 31 * D^2 * R^5 * a^8 * E

private theorem cancel_density {N D R a n E : Nat} (hd : 0 < D)
    (size : D * n ≤ pow10 13 * N^9) (edges : N^16 ≤ pow10 31 * D^2 * R^5 * a^8 * E) :
    n*n ≤ pow10 26 * pow10 31 * N^2 * R^5 * a^8 * E := by
  have sq := Nat.pow_le_pow_left size 2
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, show 9 * 2 = 2 + 16 by decide,
    Nat.pow_add, show (pow10 13)^2 = pow10 26 by decide, Nat.pow_two n] at sq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd (n := 2))
  exact Nat.le_trans sq (Nat.le_trans
    (Nat.mul_le_mul_left (pow10 26) (Nat.mul_le_mul_left (N^2) edges)) (Nat.le_of_eq (by ac_rfl)))

private theorem exponent_bound (b c e f : Nat) (h : 26 + 31 + b * 2 + c * 5 + e * 8 ≤ f) :
    pow10 26 * pow10 31 * (pow10 b)^2 * (pow10 c)^5 * (pow10 e)^8 ≤ pow10 f := by
  simp only [pow10, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem edge_budget {D n E : Nat} (hd : 0 < D) (size : D * n ≤ pow10 13 * (pow10 4000000)^9)
    (edges : EdgeEstimate (pow10 4000000) D E) : n*n ≤ pow10 15999960 * E := by
  obtain ⟨R, a, hR, ha, h⟩ := edges
  refine Nat.le_trans (cancel_density hd size h) (Nat.mul_le_mul_right _ ?_)
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 5))
    (Nat.pow_le_pow_left ha 8)) (exponent_bound _ _ _ _ (by decide))

end PointCount
