import PointCount.Configuration
import PointCount.Count

/-!
Specialization of the two forbidden-support families to the orthogonality graph
on a finite list of integer representatives. Supports are recorded in ambient
order, regardless of how many orderings or bipartitions witness a violation.
-/

namespace PointCount
open Configuration BooleanCount Selection
variable {α : Type} [DecidableEq α]

/-- A support is forbidden if its entries in some order have no perpendicular pair. -/
noncomputable def independentSets (u : List α) (v : α → Vector9) (m : Nat) :
    List (List α) := by
  classical
  exact (layer u ((m + 44) / 45)).filter fun a =>
    decide (∃ b, a.Perm b ∧ incidence v b ≠ 0)

/-- Only distinct indices occur in the size-20 layer. No constraints are imposed
on pairs within a side. Each support is counted once, even for several labels. -/
noncomputable def bicliques (u : List α) (v : α → Vector9) : List (List α) := by
  classical
  exact (layer u 20).filter fun a =>
    decide (∃ s t, a.Perm (s ++ t) ∧ s.length = 10 ∧ t.length = 10 ∧
      ∀ i ∈ s, ∀ j ∈ t, dot (v i) (v j) = 0)

noncomputable def tuples (u : List α) (v : α → Vector9) (m : Nat) :=
  ordered u m (independentSets u v m ++ bicliques u v)

/-- A quantitative point count conditional on the size of the input, the
full-ball bound on forbidden supports, and the record cover and its mass. -/
theorem rational_count {u : List α} (hu : u.Nodup) (v : α → Vector9) {m : Nat}
    (records : List (List α → Bool))
    (hn : pow10 35500000 ≤ u.length) (hm : m ≤ pow10 16000000)
    (upper : (bicliques u v).length ≤ pow10 400 * (pow10 4000000)^90)
    (cover : Covered u m (independentSets u v m) records)
    (loss : pow10 2000 * mass records (layer u m) ≤ (layer u m).length) :
    (tuples u v m).Nodup ∧
    (pow10 1000 - 1) * falling u.length m < pow10 1000 * (tuples u v m).length ∧
    (tuples u v m).length ≤ falling u.length m := by
  refine ⟨ordered_nodup hu m _, ordered_bounds hu _ _ records hn hm ?_ upper cover loss⟩
  intro a ha
  exact mem_layer.mp (List.mem_filter.mp ha).1

omit [DecidableEq α] in
private theorem index_injective {t : List α} (h : t.Nodup) {i j : Fin t.length}
    (eq : t.get i = t.get j) : i = j :=
  Fin.ext ((List.Nodup.getElem_inj h).mp eq)

omit [DecidableEq α] in
private theorem index_nodup {t : List α} (ht : t.Nodup) {a : List (Fin t.length)} (ha : a.Nodup) :
    (a.map t.get).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (index_injective ht eq)) ha

omit [DecidableEq α] in
private theorem index_subset {t : List α} (a : List (Fin t.length)) : a.map t.get ⊆ t := by
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact t.get_mem i

omit [DecidableEq α] in
private theorem incidence_map (v : α → Vector9) {t : List α} (s : List (Fin t.length)) :
    incidence v (s.map t.get) = incidence (v ∘ t.get) s := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [incidence, ih, Function.comp_def]

/-- A canonical support cannot be contained in a tuple whose Boolean equation vanishes. -/
private theorem missing {u t b : List α} (hu : u.Nodup) (sub : t ⊆ u)
    (hb : b.Nodup) (bt : b ⊆ t) {fs : List (List α)} (hz : equation fs t = 0) :
    canonical u b ∉ fs := by
  have perm := canonical_perm hu hb (bt.trans sub)
  intro mem
  exact (avoids_iff fs t).mp ((equation_zero fs t).mp hz) _ mem (perm.subset.trans bt)

/-- Every counted tuple gives distinct lines, no complete bipartite graph
with ten vertices on each side, and no 45-coloring. No loss estimates enter. -/
theorem tuple_obstruction {u t : List α} (hu : u.Nodup) {v : α → Vector9} {m : Nat}
    (positive : 0 < m) (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    (mem : t ∈ tuples u v m) :
    t.length = m ∧ (∀ i j : Fin t.length, i ≠ j → ¬SameLine (v (t.get i)) (v (t.get j))) ∧
    ¬HasBiclique (v ∘ t.get) ∧
    ¬ ∃ col : Fin t.length → Fin 45, ∀ i j, i ≠ j →
      dot (v (t.get i)) (v (t.get j)) = 0 → col i ≠ col j := by
  classical
  obtain ⟨nd, len, sub, ih, bh⟩ := (mem_ordered hu).mp mem
  have nonzero (i : Fin t.length) : v (t.get i) ≠ fun _ => 0 := nz _ (sub (t.get_mem i))
  refine ⟨len, configuration_conclusion (len.symm ▸ positive) (v ∘ t.get) nonzero ?_ ?_ ?_⟩
  · apply (separation_iff _ nonzero).mpr
    intro i j ne
    exact sep _ (sub (t.get_mem i)) _ (sub (t.get_mem j)) (fun eq => ne (index_injective nd eq))
  · intro s hs size
    apply Classical.byContradiction
    intro nonzeroProd
    have hnd := index_nodup nd (hs.nodup (List.nodup_finRange _))
    have subset := index_subset s
    have p := canonical_perm hu hnd (subset.trans sub)
    apply missing hu sub hnd subset ih
    apply List.mem_filter.mpr
    refine ⟨mem_layer.mpr ⟨List.filter_sublist, ?_⟩, decide_eq_true ⟨_, p, ?_⟩⟩
    · rw [p.length_eq, List.length_map, size, len]
    · rw [incidence_map]
      exact nonzeroProd
  · apply (cross_open_iff _ nonzero).mpr
    rintro ⟨s, r, ⟨ls, lr, hnd⟩, edges⟩
    have sub' := index_subset (s ++ r)
    have hd := index_nodup nd hnd
    have p := canonical_perm hu hd (sub'.trans sub)
    apply missing hu sub hd sub' bh
    apply List.mem_filter.mpr
    refine ⟨mem_layer.mpr ⟨List.filter_sublist, ?_⟩,
      decide_eq_true ⟨s.map t.get, r.map t.get, ?_, ?_, ?_, ?_⟩⟩
    · rw [p.length_eq, List.length_map, List.length_append, ls, lr]
    · rw [← List.map_append]
      exact p
    · rw [List.length_map, ls]
    · rw [List.length_map, lr]
    · intro i hi j hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
      exact edges a ha b hb

end PointCount
