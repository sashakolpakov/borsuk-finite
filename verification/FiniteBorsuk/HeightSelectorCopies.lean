import FiniteBorsuk.HeightSelectorRule

/-!
# Counting every labeling of a forbidden copy

List all orderings of each 20-element support, keeping those that give
perpendicularity across the first ten and last ten positions. Their
events test containment of the support, with one event per labeling.
The bound on the number of supports has room for a factor of 20!.
-/

namespace FiniteBorsuk.HeightSelector
open PointCount Configuration BooleanCount Selection
variable {α : Type} [DecidableEq α]

def crosses (v : α → Vector9) (w : List α) :=
  (w.take 10).all fun a => (w.drop 10).all fun b => decide (dot (v a) (v b) = 0)

def labels (v : α → Vector9) (a : List α) := (orders 20 a).filter (crosses v)

def copies (u : List α) (v : α → Vector9) :=
  (layer u 20).flatMap fun a => (labels v a).map fun _ => a

theorem labels_iff {a w : List α} {v : α → Vector9} (ha : a.length = 20) :
    w ∈ labels v a ↔ a.Perm w ∧
      ∀ x ∈ w.take 10, ∀ y ∈ w.drop 10, dot (v x) (v y) = 0 := by
  simp only [labels, List.mem_filter, mem_orders ha, crosses, List.all_eq_true, decide_eq_true_eq]

private theorem witnesses {a : List α} (ha : a.length = 20) (v : α → Vector9) :
    (∃ w, w ∈ labels v a) ↔ ∃ s t, a.Perm (s ++ t) ∧ s.length = 10 ∧ t.length = 10 ∧
      ∀ i ∈ s, ∀ j ∈ t, dot (v i) (v j) = 0 := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨p,c⟩ := (labels_iff ha).mp hw
    have len := p.length_eq.symm.trans ha
    refine ⟨w.take 10,w.drop 10,?_,?_,?_,c⟩
    · rwa [List.take_append_drop]
    · simp [len]
    · simp [len]
  rintro ⟨s,t,p,hs,_,c⟩
  refine ⟨s++t,(labels_iff ha).mpr ⟨p,?_⟩⟩
  rw [← hs,List.take_left,List.drop_left]
  exact c

theorem copies_iff {u a : List α} (v : α → Vector9) :
    a ∈ copies u v ↔ a ∈ bicliques u v := by
  classical
  rw [copies,List.mem_flatMap,bicliques,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact ⟨hs,(witnesses (mem_layer.mp hs).2 v).mp ⟨w,hw⟩⟩
  rintro ⟨ha,h⟩
  obtain ⟨w,hw⟩ := (witnesses (mem_layer.mp ha).2 v).mpr h
  exact ⟨a,ha,List.mem_map.mpr ⟨w,hw,rfl⟩⟩

theorem copies_support {u a : List α} {v : α → Vector9}
    (h : a ∈ copies u v) : a.Sublist u ∧ a.length = 20 :=
  mem_layer.mp (List.mem_filter.mp ((copies_iff v).mp h)).1

theorem copies_size (u : List α) (v : α → Vector9) :
    (copies u v).length ≤ fact 20 * (bicliques u v).length := by
  classical
  unfold copies bicliques
  have go (xs : List (List α)) (all : ∀ a ∈ xs, a.length = 20) :
      (xs.flatMap fun a => (labels v a).map fun _ => a).length ≤
        fact 20 * (xs.filter fun a => decide
          (∃ s t, a.Perm (s ++ t) ∧ s.length = 10 ∧ t.length = 10 ∧
            ∀ i ∈ s, ∀ j ∈ t, dot (v i) (v j) = 0)).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := all a (by simp)
      have rest := ih (fun b hb => all b (List.mem_cons_of_mem a hb))
      rw [List.flatMap_cons,List.length_append,List.length_map,List.filter_cons]
      split
      · rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ (fact 20)]
        have one : (labels v a).length ≤ fact 20 :=
          Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (orders_length ha))
        exact Nat.add_le_add one rest
      · rename_i no
        have hn : ¬∃ w, w ∈ labels v a :=
          fun ex => no (decide_eq_true ((witnesses ha v).mp ex))
        have nil : labels v a = [] := by
          apply Classical.byContradiction
          intro h
          exact hn (List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero (fun e =>
            h (List.length_eq_zero_iff.mp e))))
        rwa [nil,List.length_nil,Nat.zero_add]
  exact go _ (fun _ ha => (mem_layer.mp ha).2)

private theorem decimal {n : Nat} (h : n + 1 ≤ 10^7) :
    fact 20 * (100 * Bipartite.rate (n+1)^9) ≤ 10^400 * (10^n)^90 := by
  have f : fact 20 ≤ 10^19 := by decide
  have p := Nat.mul_le_mul_right (10^18 * (10^(n+1))^10) h
  rw [Bipartite.rate, show 100 = (10:Nat)^2 by decide]
  apply Nat.le_trans (Nat.mul_le_mul f (Nat.mul_le_mul_left (10^2) (Nat.pow_le_pow_left p 9)))
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 512 in
theorem labeled_bound {n : Nat} (he : n+1 ≤ 10^7) {u : List α} (hu : u.Nodup) (v : α → Vector9)
    (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Bipartite.Box (pow10 n) (v a)) :
    (copies u v).length ≤ pow10 400 * (pow10 n)^90 := by
  unfold Selection.pow10 at bd ⊢
  exact Nat.le_trans (copies_size u v) (Nat.le_trans (Nat.mul_le_mul_left _
    (Bipartite.supports (n := n) v hu inj bd)) (decimal he))

end FiniteBorsuk.HeightSelector
