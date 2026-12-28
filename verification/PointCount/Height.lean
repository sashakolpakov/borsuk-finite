import PointCount.SieveLower
import PointCount.SieveUpper
import PointCount.Bipartite
import PointCount.Density
import PointCount.Scales

/-!
Sieve cardinality and selection at the manuscript's height. These proofs
use only integer counting. The two tags in the sieve estimates give a
coarser constant than the volume calculation, sufficient for the count.
-/

namespace PointCount
open Selection Configuration BooleanCount Shift Sieve Amplification Records

private theorem power_add (j k : Nat) : pow10 j * pow10 k = pow10 (j+k) :=
  (Nat.pow_add 10 j k).symm

private theorem power_nine (k : Nat) : (pow10 k)^9 = pow10 (k*9) :=
  (Nat.pow_mul 10 k 9).symm

private theorem size_comparison (k j b : Nat) (h : 1 + k*2 + j < b * 9) :
    4 * (pow10 k)^2 * pow10 j < (pow10 b)^9 := by
  have le : 4 ≤ pow10 1 := by decide
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)) ?_
  simp only [pow10, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) h

private theorem height_room {M : Nat} (ms : M ≤ pow10 160000) :
    1000 * M ≤ pow10 4000000 := by
  have h := Nat.mul_le_mul_left (pow10 3) ms
  rw [power_add] at h
  exact Nat.le_trans h (power_le (by decide))

private theorem height_floor : pow10 3999997 ≤ pow10 4000000 / 1000 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
  rw [show 1000 = pow10 3 by decide, power_add, show 3999997 + 3 = 4000000 by decide]
  exact Nat.le_refl _

private theorem height_lo {M n : Nat} (ms : M ≤ pow10 160000)
    (h : (pow10 4000000 / 1000)^9 ≤ 4 * M^2 * n) :
    pow10 35500000 < n := by
  apply Nat.lt_of_mul_lt_mul_left (a := 4 * M^2)
  have sm := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ms 2)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ sm)
    (size_comparison 160000 35500000 3999997 (by decide)))
      (Nat.le_trans (Nat.pow_le_pow_left height_floor 9) h)

private theorem height_hi {M n : Nat} (ml : 10^10 < M^2)
    (h : M^2 * n ≤ 10^10 * (pow10 4000000)^9) (pos : 0 < n) : n < pow10 36000000 := by
  have hi := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ml pos) h
  rw [power_nine, show 4000000 * 9 = 36000000 by decide] at hi
  exact Nat.lt_of_mul_lt_mul_left hi

variable {M : Nat} {w : Int} {u v : Vector9}

/-- Bounds on the number of available lines, independent of any
hypothesis on the orthogonality graph. -/
theorem height_bounds (h : Chart M u v w) (ms : M ≤ pow10 160000) (ml : 10^10 < M^2) :
    let n := (Sieve.universe M (pow10 4000000) u v).length
    pow10 35500000 < n ∧ n < pow10 36000000 ∧
      128 * M^2 * n ≤ pow10 13 * (pow10 4000000)^9 := by
  have room := height_room ms
  have le : M ≤ pow10 4000000 := Nat.le_trans (by omega : M ≤ 1000 * M) room
  have hv : (M : Int) ∣ dot v v := Int.dvd_trans (Int.dvd_mul_left _ _) h.null
  have bound := size_upper u v h.positive le hv ⟨w,h.unit⟩
  have low := height_lo ms (box_count h room)
  refine ⟨low, height_hi ml bound (Nat.lt_trans (power_pos _) low), ?_⟩
  rw [Nat.mul_assoc]
  have times := Nat.mul_le_mul_left 128 bound
  rw [← Nat.mul_assoc 128 (10^10)] at times
  exact Nat.le_trans times (Nat.mul_le_mul_right _ (by decide : 128 * 10^10 ≤ pow10 13))

attribute [local instance] Sieve.vectorEq

/-- The remaining induced-subgraph assertion. The threshold is exactly
(1/45 − 10⁻⁷) of the universe. Every list C occurs in canonical order. -/
def HeightEdges (M N : Nat) (u v : Vector9) : Prop :=
  let U := Sieve.universe M N u v
  ∀ C : List Vector9, C.Sublist U → cutoff U.length ≤ C.length →
    EdgeEstimate N (128 * M^2) (orderedPairs (orth id) C)

def CountBounds (n m : Nat) (xs : List (List Vector9)) : Prop :=
  xs.Nodup ∧
  (pow10 1000 - 1) * falling n m < pow10 1000 * xs.length ∧
  xs.length ≤ falling n m

/-- Only the edge estimate from the local analysis is needed beyond
the arithmetic chart. Both sampling errors and the two size bounds
have been discharged for the actual primitive sieve. -/
theorem height_count (h : Chart M u v w) (ms : M ≤ pow10 160000) (ml : 10^10 < M^2)
    (edges : HeightEdges M (pow10 4000000) u v) :
    let U := Sieve.universe M (pow10 4000000) u v
    let m := pow10 16000000
    pow10 35500000 < U.length ∧ U.length < pow10 36000000 ∧
    CountBounds U.length m (tuples U id m) := by
  obtain ⟨lo, hi, size⟩ := height_bounds h ms ml
  have positive : 0 < M := by have := h.positive; omega
  have nd := universe_nodup M (pow10 4000000) u v
  have upper := bicliques_upper nd id (fun _ _ _ _ eq => eq) (universe_coord_bounds _ _ _ _)
  exact ⟨lo, hi, dense_count nd id (Nat.le_of_lt lo) hi upper
    (fun C hC hc => edge_budget (Nat.mul_pos (by decide) (Nat.pow_pos positive)) size
      (edges C hC hc))⟩

end PointCount
