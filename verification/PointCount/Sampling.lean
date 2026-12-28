import PointCount.Amplification
import PointCount.Tails
import PointCount.Records

/-!
Count the samples lost to independent sets. We use a factorial moment
instead of the exponential moment in the paper. This works even if we
discard the requirement that the sample contain the record, since the
edge bound leaves room to sum over all potential records.
-/

namespace PointCount
open Selection BooleanCount Configuration Amplification Records
variable {α : Type}

private theorem moment_bound {m n r l c hits total : Nat} (hn : 0 < n)
    (hr : 0 < r) (hm : m = 10^40 * r) (hl : l = 10^32 * r)
    (small : c < cutoff n)
    (tail : hits * (((m+44)/45 - r - l)*n)^l ≤ total * (m*c)^l) :
    pow10 (digits r) * hits ≤ total := by
  have gap := power_gap (sample_gap hm hl small) (budget hr hl)
  have large := threshold_pos hr hm hl
  have pos := Nat.pow_pos (Nat.mul_pos (Nat.sub_pos_of_lt large) hn) (n := l)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ tail) ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left total gap

private theorem sum_bound (events : List (α → Bool)) (xs : List α) {D : Nat}
    (h : ∀ e ∈ events, D * (xs.filter e).length ≤ xs.length) :
    D * mass events xs ≤ events.length * xs.length := by
  induction events with
  | nil => simp [mass]
  | cons p ps ih =>
    have tail := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    change D * ((xs.filter p).length + mass ps xs) ≤ (ps.length + 1) * xs.length
    rw [Nat.mul_add, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add tail (h p (by simp))

variable [DecidableEq α]

private theorem event_bound {u F C : List α} {m r : Nat} (hu : u.Nodup)
    (hn : 0 < u.length) (hr : 0 < r) (hm : m = 10^40 * r) (hmn : m ≤ u.length)
    (size : F.length ≤ r) (sub : C.Sublist u) (small : C.length < cutoff u.length) :
    pow10 (digits r) * ((layer u m).filter (event ((m+44)/45) F C)).length ≤
      (layer u m).length := by
  let p := fun x => decide (x ∈ C)
  let l := 10^32 * r
  let k := (m+44)/45 - r
  let test := fun s : List α => decide (k ≤ s.countP p)
  have implication : ∀ s ∈ layer u m, event ((m+44)/45) F C s = true →
      ∃ e ∈ [test], e s = true := by
    intro s _ hs
    refine ⟨test, by simp, decide_eq_true ?_⟩
    have hit := (of_decide_eq_true hs).2
    rw [List.countP_eq_length_filter]
    change (m+44)/45 - r ≤ (canonical s C).length
    omega
  have bound := union_count_le _ _ _ implication
  have small' : u.countP p < cutoff u.length := by
    rw [List.countP_eq_length_filter]
    change (canonical u C).length < _
    rw [(canonical_perm hu (sub.nodup hu) sub.subset).length_eq]
    exact small
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ← List.countP_eq_length_filter] at bound
  rw [← List.countP_eq_length_filter]
  refine Nat.le_trans (Nat.mul_le_mul_left _ bound) ?_
  rw [layer_length]
  exact moment_bound hn hr hm (show l = 10^32 * r from rfl) small'
    (upper_tail u p m k l hu hmn (Nat.le_of_lt (threshold_pos hr hm rfl)))

/-- All actual records combined cost at most 10⁻²⁰⁰⁰ of the layer. -/
theorem record_loss {u : List α} (hu : u.Nodup) (edge : α → α → Bool) {m r : Nat}
    (hn : 0 < u.length) (hi : u.length < pow10 36000000) (hr : 0 < r)
    (hm : m = 10^40 * r) (hmn : m ≤ u.length) :
    pow10 2000 * mass (events edge (cutoff u.length) ((m+44)/45) r u) (layer u m) ≤
      (layer u m).length := by
  let E := events edge (cutoff u.length) ((m+44)/45) r u
  let xs := layer u m
  have per : ∀ e ∈ E, pow10 (digits r) * (xs.filter e).length ≤ xs.length := by
    intro e he
    obtain ⟨F, _, size, rfl⟩ := mem_events.mp he
    exact event_bound hu hn hr hm hmn size (residual_sublist _ _ _ _)
      (residual_lt edge (cutoff_pos hn) u F)
  have all := Nat.le_trans (sum_bound E xs per)
    (Nat.mul_le_mul_right _ (events_length_le edge (cutoff u.length) ((m+44)/45) r u))
  have bound := Nat.le_trans (Nat.mul_le_mul_right _ (record_factor hi r)) all
  rw [Nat.mul_comm (pow10 2000), Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (Nat.succ_pos _))

end PointCount
