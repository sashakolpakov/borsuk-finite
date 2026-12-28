import PointCount.Projector
import PointCount.TupleTests

/-!
Exact transport from ordered label tuples to ordered tuples of rational
projector matrices. Distinct ambient labels represent different lines, so
the map preserves the count without introducing multiplicities.
-/

namespace PointCount

open Configuration Projector

variable {α : Type} {u : List α} {v : α → Vector9} {m : Nat}

private theorem projector_injective (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    {i j : α} (hi : i ∈ u) (hj : j ∈ u) (eq : (P ∘ v) i = (P ∘ v) j) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact sep _ hi _ hj ne ((eq_iff_sameLine (nz _ hi) (nz _ hj)).mp eq)

/-- An ordered list on the ambient labels can be reconstructed from its projectors. -/
theorem map_projector_injective (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    {a b : List α} (ha : a ⊆ u) (hb : b ⊆ u)
    (eq : a.map (P ∘ v) = b.map (P ∘ v)) : a = b := by
  have len := congrArg List.length eq
  rw [List.length_map, List.length_map] at len
  apply List.ext_getElem len
  intro i hi hj
  apply projector_injective nz sep (ha (List.getElem_mem hi)) (hb (List.getElem_mem hj))
  have h := congrArg (fun l => l[i]?) eq
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h

private theorem image_nodup (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    {a : List α} (ha : a ⊆ u) : (a.map (P ∘ v)).Nodup ↔ a.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.nodup_iff_pairwise_ne]
  constructor
  · exact List.Pairwise.imp (fun ne eq => ne (congrArg _ eq))
  · exact List.Pairwise.imp_of_mem (fun hi hj ne eq =>
      ne (projector_injective nz sep (ha hi) (ha hj) eq))

private theorem lift_list {t : List Matrix} (sub : t ⊆ u.map (P ∘ v)) :
    ∃ a : List α, a ⊆ u ∧ t = a.map (P ∘ v) := by
  induction t with
  | nil => exact ⟨[], List.nil_subset _, rfl⟩
  | cons p t ih =>
    obtain ⟨hp,ht⟩ := List.cons_subset.mp sub
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,ha,rfl⟩ := ih ht
    exact ⟨i :: a, List.cons_subset.mpr ⟨hi,ha⟩, rfl⟩

variable [DecidableEq α]

/-- The actual rational matrix tuples in the count. -/
noncomputable def projectorTuples (u : List α) (v : α → Vector9) (m : Nat) :
    List (List Matrix) :=
  (tuples u v m).map (List.map (P ∘ v))

theorem projectorTuples_length (u : List α) (v : α → Vector9) (m : Nat) :
    (projectorTuples u v m).length = (tuples u v m).length :=
  List.length_map _

theorem projectorTuples_nodup (hu : u.Nodup) (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j)) :
    (projectorTuples u v m).Nodup := by
  have nd : (tuples u v m).Nodup := BooleanCount.ordered_nodup hu m _
  rw [projectorTuples, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ nd
  intro a b ha hb ne eq
  exact ne (map_projector_injective nz sep ((mem_tuples_iff hu).mp ha).2.2.1
    ((mem_tuples_iff hu).mp hb).2.2.1 eq)

/-- Exact characterization by traces of matrix products on sublists of the
tuple. The two ten-element sublists need only be disjoint. -/
theorem mem_projectorTuples_iff (hu : u.Nodup) (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j)) {t : List Matrix} :
    t ∈ projectorTuples u v m ↔
      t.Nodup ∧ t.length = m ∧ t ⊆ u.map (P ∘ v) ∧
      (∀ a : List Matrix, a.Sublist t → a.length = (m+44)/45 →
        ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ trace (mul i j) = 0) ∧
      (∀ a b : List Matrix, a.Sublist t → b.Sublist t → (a ++ b).Nodup →
        a.length = 10 → b.length = 10 → ∃ i ∈ a, ∃ j ∈ b, trace (mul i j) ≠ 0) := by
  rw [projectorTuples, List.mem_map]
  have tr {i j : α} (hi : i ∈ u) (hj : j ∈ u) :
      trace (mul ((P ∘ v) i) ((P ∘ v) j)) = 0 ↔ dot (v i) (v j) = 0 :=
    trace_mul_zero_iff (nz _ hi) (nz _ hj)
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨nd,len,sub,h₁,h₂⟩ := (mem_tuples_sublist_iff hu).mp hs
    refine ⟨(image_nodup nz sep sub).mpr nd, (List.length_map _).trans len,
      List.map_subset _ sub, ?_, ?_⟩
    · intro a ha size
      obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp ha
      rw [List.length_map] at size
      obtain ⟨i,hi,j,hj,ne,zero⟩ := h₁ _ hr size
      have iu := sub (hr.subset hi)
      have ju := sub (hr.subset hj)
      exact ⟨_,List.mem_map_of_mem hi,_,List.mem_map_of_mem hj,
        fun eq => ne (projector_injective nz sep iu ju eq), (tr iu ju).mpr zero⟩
    · intro a b ha hb nab la lb
      obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp ha
      obtain ⟨q,hq,rfl⟩ := List.sublist_map_iff.mp hb
      rw [List.length_map] at la lb
      have rs : r ++ q ⊆ u := List.append_subset.mpr
        ⟨hr.subset.trans sub,hq.subset.trans sub⟩
      rw [← List.map_append, image_nodup nz sep rs] at nab
      obtain ⟨i,hi,j,hj,ne⟩ := h₂ _ _ hr hq nab la lb
      exact ⟨_,List.mem_map_of_mem hi,_,List.mem_map_of_mem hj,
        fun eq => ne ((tr (sub (hr.subset hi)) (sub (hq.subset hj))).mp eq)⟩
  · rintro ⟨nd,len,sub,h₁,h₂⟩
    obtain ⟨s,hs,rfl⟩ := lift_list sub
    rw [List.length_map] at len
    refine ⟨s,(mem_tuples_sublist_iff hu).mpr ?_,rfl⟩
    refine ⟨(image_nodup nz sep hs).mp nd,len,hs,?_,?_⟩
    · intro a ha size
      obtain ⟨i,hi,j,hj,ne,zero⟩ :=
        h₁ _ (ha.map (P ∘ v)) ((List.length_map _).trans size)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      exact ⟨r,hr,q,hq,fun eq => ne (congrArg _ eq),
        (tr (hs (ha.subset hr)) (hs (ha.subset hq))).mp zero⟩
    · intro a b ha hb nab la lb
      have s' : a ++ b ⊆ u := List.append_subset.mpr
        ⟨ha.subset.trans hs,hb.subset.trans hs⟩
      have nd' := (image_nodup nz sep s').mpr nab
      rw [List.map_append] at nd'
      obtain ⟨i,hi,j,hj,ne⟩ := h₂ _ _ (ha.map _) (hb.map _) nd'
        ((List.length_map _).trans la) ((List.length_map _).trans lb)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      exact ⟨r,hr,q,hq,fun eq => ne
        ((tr (hs (ha.subset hr)) (hs (hb.subset hq))).mpr eq)⟩

end PointCount
