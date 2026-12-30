import PointCount.Paper

/-!
# Counting completions after vertex decisions

The selected and excluded lists are A and B. The completion counters
use BooleanCount.traceIE, a signed sum of binomial coefficients.
For a record event, first force all its required vertices. Then subtract
the assignments that avoid every sufficiently large residual support.
This formula allows A to meet either the record or its residual set.
It also returns zero on inconsistent partial choices.
-/

namespace FiniteBorsuk.HeightSelector
open PointCount Records BooleanCount Selection

variable {α : Type} [DecidableEq α]

structure Spec (α : Type) where
  F : List α
  C : List α
  k : Nat

def Spec.test (e : Spec α) : List α → Bool := event e.k e.F e.C

/-- For the bipartite event there is just a required support. -/
def copy (f : List α) : Spec α := ⟨f, [], 0⟩

theorem test_copy (f : List α) : (copy f).test = hit f := by
  funext s
  simp [Spec.test, copy, event, hit]

def ban (B : List α) := B.map fun b => [b]

theorem avoids_ban {s B : List α} : avoids (ban B) s = true ↔ ∀ x ∈ B, x ∉ s := by
  rw [avoids_iff]
  simp [ban,List.cons_subset]

def pool (u : List α) (m : Nat) (A B : List α) :=
  (layer u m).filter fun s => hit A s && avoids (ban B) s

def ways (u : List α) (m : Nat) (A B : List α) :=
  (traceIE u m A (ban B)).toNat

theorem ways_eq {u : List α} (hu : u.Nodup) (m : Nat) (A B : List α) :
    ways u m A B = (pool u m A B).length := by
  rw [ways,traceIE_eq_count hu,Int.toNat_natCast,List.countP_eq_length_filter,pool]

def Spec.targets (e : Spec α) (u : List α) :=
  layer (canonical u e.C) (e.k - e.F.length)

private theorem targets_iff {u s : List α} (hu : u.Nodup) (hs : s.Sublist u) (e : Spec α) :
    (!avoids (e.targets u) s) = true ↔ e.k ≤ e.F.length + (canonical s e.C).length := by
  have ex : (∃ t ∈ e.targets u, t ⊆ s) ↔ e.k ≤ e.F.length + (canonical s e.C).length := by
    constructor
    · rintro ⟨t,ht,sub⟩
      obtain ⟨ht,len⟩ := mem_layer.mp ht
      have nd : t.Nodup := ht.nodup (List.filter_sublist.nodup hu)
      have le := nd.length_le_of_subset (l₂ := canonical s e.C) (by
        intro i hi
        exact List.mem_filter.mpr ⟨sub hi, (List.mem_filter.mp (ht.subset hi)).2⟩)
      omega
    · intro h
      have sub : (canonical s e.C).Sublist (canonical u e.C) := hs.filter _
      refine ⟨(canonical s e.C).take (e.k-e.F.length),mem_layer.mpr
        ⟨(List.take_sublist _ _).trans sub,?_⟩,?_⟩
      · rw [List.length_take,Nat.min_eq_left (by omega)]
      · exact ((List.take_sublist _ _).trans List.filter_sublist).subset
  rw [← ex, Bool.not_eq_true', ← Bool.not_eq_true, avoids_iff]
  exact ⟨fun h => Classical.byContradiction fun h' =>
    h fun a ha ha' => h' ⟨a,ha,ha'⟩, fun ⟨a,ha,sub⟩ h => h a ha sub⟩

def Spec.cost (e : Spec α) (u : List α) (m : Nat) (A B : List α) : Nat :=
  ways u m (A ++ e.F) B - (traceIE u m (A ++ e.F) (ban B ++ e.targets u)).toNat

theorem cost_eq {u : List α} (hu : u.Nodup) (m : Nat) (A B : List α) (e : Spec α) :
    e.cost u m A B = ((pool u m A B).filter e.test).length := by
  let P := pool u m (A ++ e.F) B
  let f := avoids (e.targets u)
  have missed : (traceIE u m (A ++ e.F) (ban B ++ e.targets u)).toNat =
      (P.filter f).length := by
    rw [traceIE_eq_count hu, Int.toNat_natCast, List.countP_eq_length_filter]
    unfold P pool
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro s _
    simp only [f,avoids,List.all_append]
    grind
  have matched : (pool u m A B).filter e.test = P.filter (fun s => !f s) := by
    unfold P pool
    rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro s hs
    apply Bool.eq_iff_iff.mpr
    simp only [f, Spec.test, event, Bool.and_eq_true, hit, decide_eq_true_eq, List.append_subset,
      targets_iff hu (mem_layer.mp hs).1 e]
    exact ⟨fun ⟨⟨j,k⟩,h,b⟩ => ⟨k,⟨h,j⟩,b⟩, fun ⟨k,⟨h,j⟩,b⟩ => ⟨⟨j,k⟩,h,b⟩⟩
  rw [Spec.cost, ways_eq hu, missed, matched]
  have h : (P.filter f).length + (P.filter (fun s => !f s)).length = P.length := by
    simpa only [List.length_append] using (List.filter_append_perm f P).length_eq
  change P.length - _ = _
  omega

def total (u : List α) (m : Nat) (E : List (Spec α)) (A B : List α) :=
  (E.map fun e => e.cost u m A B).sum

theorem total_eq {u : List α} (hu : u.Nodup) (m : Nat) (E : List (Spec α)) (A B : List α) :
    total u m E A B = mass (E.map Spec.test) (pool u m A B) := by
  simp only [total,mass,List.map_map,Function.comp_def,cost_eq hu]

end FiniteBorsuk.HeightSelector
