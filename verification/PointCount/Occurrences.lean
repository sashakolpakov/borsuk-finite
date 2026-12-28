import PointCount.Falling
import PointCount.Selection

/-! Counting occurrences of the labeled forbidden supports in a fixed-size layer. -/
namespace PointCount
open BooleanCount

/-- The exact fraction containing a prescribed k-set is at most (m/n)^k.
This formulation needs no division, including when k exceeds m. -/
theorem support_bound (n m k : Nat) (le : m ≤ n) :
    coefficient n m k * n^k ≤ m^k * choose n m := by
  induction k with
  | zero => simp [coefficient]
  | succ k ih =>
    by_cases hk : k+1 ≤ m
    · have hn : k+1 ≤ n := Nat.le_trans hk le
      unfold coefficient at ih ⊢
      rw [ite_eq_left hk]
      rw [ite_eq_left (by omega)] at ih
      let a := choose (n-(k+1)) (m-(k+1))
      let b := choose (n-k) (m-k)
      have eqn : n - k = n-(k+1) + 1 := by omega
      have eqm : m - k = m-(k+1) + 1 := by omega
      have sub : a ≤ b := by
        unfold a b
        rw [eqn, eqm, choose]
        exact Nat.le_add_left _ _
      have eq : b * (m-k) = a * (n-k) := by
        unfold a b
        rw [eqn, eqm]
        exact pascal_ratio _ _
      have h : a * n ≤ b * m := by
        have h1 := Nat.mul_le_mul_right k sub
        have h2 : a * n = a * (n-k) + a * k := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have h3 : b * m = b * (m-k) + b * k := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      calc
        a * n^(k+1) = a * n * n^k := by rw [Nat.pow_succ, Nat.mul_comm (n^k), Nat.mul_assoc]
        _ ≤ b * m * n^k := Nat.mul_le_mul_right _ h
        _ = b * n^k * m := Nat.mul_right_comm _ _ _
        _ ≤ m^k * choose n m * m := Nat.mul_le_mul_right _ ih
        _ = m^(k+1) * choose n m := by rw [Nat.pow_succ, Nat.mul_right_comm]
    · simp [coefficient, hk]

variable {α : Type} [DecidableEq α]

/-- List the support of each labeled copy in ambient order. Different labels
can give the same support and are counted separately. -/
theorem occurrences {u : List α} (hu : u.Nodup) {m k : Nat} (le : m ≤ u.length)
    (copies : List (List α)) (sizes : ∀ f ∈ copies, f.Sublist u ∧ f.length = k) :
    Selection.mass (copies.map hit) (layer u m) * u.length^k ≤
      copies.length * m^k * (layer u m).length := by
  induction copies with
  | nil => simp [Selection.mass]
  | cons f fs ih =>
    obtain ⟨sub, len⟩ := sizes f (by simp)
    have rest := ih (fun g hg => sizes g (List.mem_cons_of_mem _ hg))
    have a : ((layer u m).filter (hit f)).length * u.length^k ≤ m^k * (layer u m).length := by
      rw [← List.countP_eq_length_filter, monomial_count sub hu, len, layer_length]
      exact support_bound _ _ _ le
    have total : Selection.mass ((f :: fs).map hit) (layer u m) =
        ((layer u m).filter (hit f)).length + Selection.mass (fs.map hit) (layer u m) := by
      simp [Selection.mass]
    rw [total, Nat.add_mul, List.length_cons, Nat.succ_mul, Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add rest a

end PointCount
