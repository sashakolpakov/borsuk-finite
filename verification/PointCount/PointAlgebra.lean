import PointCount.Quotient
import PointCount.Variety
import PointCount.Paper

/-!
Use the actual two polynomial sums. The bipartite sum has one term
for each ordered pair of perpendicular ten-element sets, including
all multiplicities from different splits of the same support.
-/

namespace PointCount
open BooleanCount BooleanAlgebra Configuration

variable {α : Type} [DecidableEq α] {u : List α} {v : α → Vector9}

noncomputable def crossSupports (u : List α) (v : α → Vector9) : List (List α) := by
  classical
  exact (layer u 10).flatMap fun a =>
    ((layer u 10).filter fun b => decide
      (∀ i ∈ a, ∀ j ∈ b, dot (v i) (v j) = 0)).map (fun b => a ++ b)

private theorem cross_avoid (hu : u.Nodup) (nz : ∀ x ∈ u, v x ≠ fun _ => 0) (t : List α) :
    avoids (bicliques u v) t = avoids (crossSupports u v) t := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [avoids_iff, avoids_iff]
  constructor
  · intro ok c hc sub
    obtain ⟨a, ha, pair⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp pair
    obtain ⟨sb, perp⟩ := List.mem_filter.mp hb
    obtain ⟨la, lena⟩ := mem_layer.mp ha
    obtain ⟨lb, lenb⟩ := mem_layer.mp sb
    have all := of_decide_eq_true perp
    have nd : (a ++ b).Nodup := by
      apply List.nodup_append.mpr
      exact ⟨la.nodup hu, lb.nodup hu, fun x hx y hy eq => by
        subst y
        exact Int.ne_of_gt (dot_pos (nz x (la.subset hx))) (all x hx x hy)⟩
    have p := canonical_perm hu nd (List.append_subset.mpr ⟨la.subset, lb.subset⟩)
    apply ok _ _ (p.subset.trans sub)
    apply List.mem_filter.mpr
    refine ⟨mem_layer.mpr ⟨List.filter_sublist,?_⟩, decide_eq_true ⟨a,b,p,lena,lenb,all⟩⟩
    rw [p.length_eq,List.length_append,lena,lenb]
  · intro ok c hc sub
    obtain ⟨lc, h⟩ := List.mem_filter.mp hc
    obtain ⟨a,b,p,lena,lenb,perp⟩ := of_decide_eq_true h
    have ss := (mem_layer.mp lc).1
    have nd := p.nodup (ss.nodup hu)
    have vu := List.append_subset.mp (p.symm.subset.trans ss.subset)
    have va := canonical_perm hu (List.nodup_append.mp nd).1 vu.1
    have vb := canonical_perm hu (List.nodup_append.mp nd).2.1 vu.2
    apply ok (canonical u a ++ canonical u b) _ ((va.append vb).subset.trans
      (p.symm.subset.trans sub))
    apply List.mem_flatMap.mpr
    refine ⟨canonical u a, mem_layer.mpr ⟨List.filter_sublist, va.length_eq.trans lena⟩,
      List.mem_map.mpr ⟨canonical u b, List.mem_filter.mpr
        ⟨mem_layer.mpr ⟨List.filter_sublist, vb.length_eq.trans lenb⟩, ?_⟩, rfl⟩⟩
    exact decide_eq_true (fun i hi j hj => perp i (va.subset hi) j (vb.subset hj))

theorem projector_basis_count (hu : u.Nodup) (nz : ∀ x ∈ u, v x ≠ fun _ => 0) (m : Nat) :
    (projectorTuples u v m).length =
    fact m * (basis u m (independentSets u v m) (crossSupports u v)).length := by
  have same : valid u m (independentSets u v m ++ bicliques u v) =
      valid u m (independentSets u v m ++ crossSupports u v) := by
    apply List.filter_congr
    intro t _
    have h := cross_avoid hu nz t
    simp only [avoids, List.all_append] at h ⊢
    rw [h]
  rw [projectorTuples_length, tuples, ordered_length, basis_length, same]

end PointCount
