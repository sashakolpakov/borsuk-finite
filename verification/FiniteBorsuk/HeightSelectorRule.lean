import FiniteBorsuk.HeightSelectorCounts

/-!
# The binomial branch rule agrees with the finite conditional expectation rule

The walk makes one binary decision per vertex. Only partial assignments
and counts of completions are used. The comparison is by cross-products,
so no division is needed. If exclusion is feasible it wins ties.
-/

namespace FiniteBorsuk.HeightSelector
open PointCount BooleanCount Selection

variable {α : Type} [DecidableEq α]

def member (x : α) (s : List α) : Bool := decide (x ∈ s)

def preferNo (u : List α) (m : Nat) (E : List (Spec α)) (A B : List α) (x : α) : Bool :=
  decide (0 < ways u m A (x :: B) ∧
    total u m E A (x :: B) * ways u m (x :: A) B ≤
    total u m E (x :: A) B * ways u m A (x :: B))

def walk (u : List α) (m : Nat) (E : List (Spec α)) : List α → List α → List α → List α
  | [], A, _ => canonical u A
  | x :: xs, A, B =>
    if preferNo u m E A B x then walk u m E xs A (x :: B)
    else walk u m E xs (x :: A) B

def run (u : List α) (m : Nat) (E : List (Spec α)) := walk u m E u [] []

theorem branch_eq {u : List α} (hu : u.Nodup) (m : Nat) (E : List (Spec α))
    (A B : List α) (x : α) :
    branch (E.map Spec.test) (member x) (pool u m A B) =
      if preferNo u m E A B x then pool u m A (x :: B) else pool u m (x :: A) B := by
  have yes : (pool u m A B).filter (member x) = pool u m (x :: A) B := by
    unfold pool
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    apply Bool.eq_iff_iff.mpr
    simp only [member,hit,decide_eq_true_eq,Bool.and_eq_true,List.cons_subset,and_assoc]
  have no : (pool u m A B).filter (fun s => ! member x s) = pool u m A (x :: B) := by
    unfold pool
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    apply Bool.eq_iff_iff.mpr
    simp only [member,Bool.and_eq_true,avoids_ban,List.forall_mem_cons,Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  simp only [branch, no, yes, preferNo, decide_eq_true_eq, ways_eq hu, total_eq hu]

private theorem canon {u s : List α} (hu : u.Nodup) (hs : s.Sublist u) :
    canonical u s = s := by
  have perm := canonical_perm hu (hs.nodup hu) hs.subset
  have step := hs.filter (fun x => decide (x ∈ s))
  have same : s.filter (fun x => decide (x ∈ s)) = s := by simp [List.filter_eq_self]
  rw [same] at step
  exact (step.eq_of_length perm.length_eq.symm).symm

private theorem pool_unique {u A B : List α} {m : Nat} (hu : u.Nodup)
    (complete : ∀ x ∈ u, x ∈ A ∨ x ∈ B) {s : List α}
    (hs : s ∈ pool u m A B) : s = canonical u A := by
  obtain ⟨mem,h⟩ := List.mem_filter.mp hs
  have a : A ⊆ s := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have b := avoids_ban.mp (Bool.and_eq_true_iff.mp h).2
  have e : ∀ x ∈ u, x ∈ s ↔ x ∈ A := by
    intro x hx
    exact ⟨fun h' => (complete x hx).resolve_right (fun k => b x k h'),fun k => a k⟩
  refine (canon hu (mem_layer.mp mem).1).symm.trans ?_
  exact List.filter_congr fun x hx => by simp only [e x hx]

theorem walk_eq {u : List α} (hu : u.Nodup) (m : Nat) (E : List (Spec α))
    (L A B : List α) (all : ∀ x ∈ u, x ∈ A ∨ x ∈ B ∨ x ∈ L) {s : List α}
    (h : select (E.map Spec.test) (L.map member) (pool u m A B) = some s) :
    walk u m E L A B = s := by
  induction L generalizing A B with
  | nil =>
    change (pool u m A B).head? = some s at h
    have hs : s ∈ pool u m A B := by
      cases e : pool u m A B with
      | nil => simp [e] at h
      | cons x xs => simp [e] at h; simp [h]
    exact (pool_unique hu (by simpa using all) hs).symm
  | cons x xs ih =>
    rw [List.map_cons,select,branch_eq hu] at h
    rw [walk]
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      exact ih A (x :: B) (fun i hi => by
        have hi' := all i hi
        simp only [List.mem_cons] at hi' ⊢
        grind) h
    · rename_i hn
      rw [ite_eq_right hn] at h
      exact ih (x :: A) B (fun i hi => by
        have hi' := all i hi
        simp only [List.mem_cons] at hi' ⊢
        grind) h

theorem separates {u : List α} (hu : u.Nodup) (m : Nat) :
    Separates (u.map member) (layer u m) := by
  intro s hs t ht agree
  rw [← canon hu (mem_layer.mp hs).1,← canon hu (mem_layer.mp ht).1]
  exact List.filter_congr fun x hx => agree _ (List.mem_map_of_mem (f := member) hx)

theorem run_eq {u : List α} (hu : u.Nodup) {m : Nat} {E : List (Spec α)} {s : List α}
    (h : select (E.map Spec.test) (u.map member) (layer u m) = some s) :
    run u m E = s := by
  refine walk_eq hu m E u [] [] (fun _ hx => .inr (.inr hx)) ?_
  have pool0 : pool u m [] [] = layer u m := by
    exact List.filter_eq_self.mpr (by simp [hit,ban,avoids])
  rwa [pool0]

end FiniteBorsuk.HeightSelector
