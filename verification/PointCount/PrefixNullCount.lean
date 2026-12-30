import PointCount.PrefixNull

/-! Counting the image of correction in the original seven parameters.
For a fixed output, the tag has m/4 possibilities and determines
the input modulo m. -/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration Bipartite

def Test (m : Nat) (u v : Vector9) (w g : Int) (b : Param) :=
  NullPair.Hit m (lift u v w g b)

namespace NullPair
variable {m : Nat} {u v P V : Vector9} {w g : Int}

theorem compressed_count {α : Type} (h : NullPair m u v P V) (k : Basis m u v w g)
    (hm : 0 < m) (d : 4 ∣ m) (l : List α) (nd : l.Nodup)
    (f : α → Vector9) (orth : ∀ a ∈ l, Orth m u v (f a))
    (ready : ∀ a ∈ l, Ready m P V (f a))
    (inj : ∀ a ∈ l, ∀ b ∈ l, Cong m (f a) (f b) → a = b)
    (o : Param) : l.length ≤ (m/4) * count o m (Test m u v w g) := by
  let C := fun a => correct m P V (f a)
  let r := fun a => read (eta u v) (C a)
  let F := fun a => ((tag m (f a)).toNat,wrap o m (r a))
  let T := select (box o m) (Test m u v w g)
  let L := (List.range (m/4)).flatMap fun t => T.map (fun b => (t,b))
  have nd' : (l.map F).Nodup := by
    apply map_unique nd
    intro a ha b hb eq
    have pair := Prod.mk.inj eq
    apply inj a ha b hb
    apply h.retrieve
    · exact k.unique (h.correct_orth (orth a ha)) (h.correct_orth (orth b hb))
        ((wrap_eq hm o _ _).mp pair.2)
    · exact (tag_range hm d (f a)).2.symm.trans
        ((congrArg Int.ofNat pair.1).trans (tag_range hm d (f b)).2)
  have sub : l.map F ⊆ L := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    refine List.mem_flatMap.mpr ⟨_,(tag_range hm d (f a)).1, List.mem_map.mpr
      ⟨wrap o m (r a),mem_select.mpr ⟨mem_box.mpr (wrap_inside hm _ _),?_⟩,rfl⟩⟩
    have ec := k.section (h.correct_orth (orth a ha))
    have eq := (k.same.mpr (wrap_cong o m (r a)).symm).trans ec
    exact (Hit.congr eq).mpr (h.correct_hit d (ready a ha))
  have len : L.length = (m/4) * T.length := by
    rw [show L.length = (List.range (m/4)).length * T.length from
      flat_len _ _ _ (fun _ _ => List.length_map _),List.length_range]
  have e := nd'.length_le_of_subset sub
  rw [List.length_map,len] at e
  exact e

end NullPair
end PointCount.Prefix
