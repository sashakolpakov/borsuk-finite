import PointCount.Height
import PointCount.SieveData

/-!
The literal input of the published dimension-44 theorem. Counting
vectors or counting their rational projective lines gives the same
answer because the list is primitive and the linear residue fixes sign.
-/

namespace PointCount.Paper
open Selection Configuration SieveData

attribute [local instance] Sieve.vectorEq

local notation "N" => pow10 4000000
local notation "m" => pow10 16000000
def A := Sieve.universe M N u v
def n := A.length
noncomputable def samples := tuples A id m

theorem modulus_bound : M ≤ pow10 160000 := by
  rw [modulus]
  exact (Scales.scale_bounds J_upper (i := 0) (by decide)).1

theorem modulus_large : 10^10 < M^2 := by
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left J_lower 32) 2
  rw [← modulus] at h
  exact Nat.lt_of_lt_of_le (by decide : 10^10 < (3^32)^2) h

theorem nodup : A.Nodup := Sieve.universe_nodup _ _ _ _

theorem nonzero : ∀ x ∈ A, x ≠ fun _ => 0 := Sieve.universe_nonzero _ _ _ _

theorem distinct : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ SameLine x y :=
  Sieve.universe_distinct (Nat.lt_of_lt_of_le (by decide) chart.positive) _ _ _

/-- Both strict inequalities for n hold unconditionally. -/
theorem size : pow10 35500000 < n ∧ n < pow10 36000000 := by
  obtain ⟨lo, hi, _⟩ := height_bounds chart modulus_bound modulus_large
  exact ⟨lo, hi⟩

/-- The support count is unconditional even before imposing the congruences. -/
theorem bipartite : (bicliques A id).length ≤ pow10 400 * N^90 := by
  exact bicliques_upper nodup id (fun _ _ _ _ eq => eq) (Sieve.universe_coord_bounds _ _ _ _)

/-- The induced ordered-pair estimate is the remaining analytic input. -/
theorem count (edges : HeightEdges M N u v) :
    CountBounds n m samples := by
  exact (height_count chart modulus_bound modulus_large edges).2.2

theorem exists_sample (edges : HeightEdges M N u v) : ∃ t, t ∈ samples :=
  List.length_pos_iff_exists_mem.mp
    (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (count edges).2.1))

end PointCount.Paper
