import PointCount.Quotient

/-!
The example in Section 1. Build admissible subsets from the tail
of the list, testing only triples and quadruples containing the
new vertex. The proof relates this recursion to the quotient basis.
-/
namespace FiniteBorsuk.SixteenLines
open BooleanCount PointCount.BooleanAlgebra
abbrev V := Int × Int × Int × Int

def lines : List V :=
  [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
   (1,1,0,0),(1,-1,0,0),(1,0,1,0),(1,0,-1,0),
   (1,0,0,1),(1,0,0,-1),(0,1,1,0),(0,1,-1,0),
   (0,1,0,1),(0,1,0,-1),(0,0,1,1),(0,0,1,-1)]

def edge (x y : V) : Bool :=
  x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2 == 0

def triple : List V → Bool
  | [a,b,c] => !(edge a b || edge a c || edge b c)
  | _ => false

/-- The three possible splits of a four-set into two pairs. -/
def quad : List V → Bool
  | [a,b,c,d] =>
    let ab := edge a b && edge c d
    let ac := edge a c && edge b d
    let ad := edge a d && edge b c
    (ab && ac) || (ab && ad) || (ac && ad)
  | _ => false

def accepts (x : V) (s : List V) : Bool :=
  !(layer s 2).any (fun l => triple (x :: l)) &&
  !(layer s 3).any (fun l => quad (x :: l))

def search : List V → Nat → List (List V)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: u, m+1 => search u (m+1) ++ ((search u m).filter (accepts x)).map (x :: ·)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem search_count : (search lines 6).length = 108 := by decide +kernel

def triples (u : List V) := (layer u 3).filter triple
def quads (u : List V) := (layer u 4).filter quad


private def ok (s : List V) := !(layer s 3).any triple && !(layer s 4).any quad

private theorem ok_cons (x : V) (s : List V) :
    ok (x :: s) = (accepts x s && ok s) := by
  simp only [ok,accepts,layer,List.any_append,List.any_map,Function.comp_def,
    Bool.not_or,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

private theorem generated (u : List V) (m : Nat) : search u m = (layer u m).filter ok := by
  induction u generalizing m with
  | nil => cases m <;> rfl
  | cons x u ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [search, ih, ih, layer, List.filter_append, List.filter_map, List.filter_filter]
      simp only [Function.comp_def, ok_cons]

private theorem same_order {u a s : List V} (hu : u.Nodup)
    (hs : s.Sublist u) (ha : a.Sublist u) (h : a ⊆ s) : a.Sublist s := by
  induction u generalizing a s with
  | nil => cases ha; exact List.nil_sublist _
  | cons x u ih =>
    obtain ⟨hx,hu⟩ := List.nodup_cons.mp hu
    rcases List.sublist_cons_iff.mp hs with hs | ⟨t,rfl,ht⟩
    · rcases List.sublist_cons_iff.mp ha with ha | ⟨b,rfl,hb⟩
      · exact ih hu hs ha h
      · exact (hx (hs.subset (h List.mem_cons_self))).elim
    · have tail {b : List V} (hb : b.Sublist u) (sub : b ⊆ x :: t) : b.Sublist t := by
        apply ih hu ht hb
        intro y hy
        exact (List.mem_cons.mp (sub hy)).resolve_left (fun eq => hx (eq ▸ hb.subset hy))
      rcases List.sublist_cons_iff.mp ha with ha | ⟨b,rfl,hb⟩
      · exact (tail ha h).cons _
      · exact (tail hb ((List.subset_cons_of_subset x (List.Subset.refl _)) |>.trans h)).cons_cons _

private theorem local_test {u s : List V} (hu : u.Nodup) (hs : s.Sublist u)
    (m : Nat) (p : List V → Bool) :
    avoids ((layer u m).filter p) s = (!(layer s m).any p) := by
  apply Bool.eq_iff_iff.mpr
  rw [avoids_iff]
  simp only [Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro h a ha
    obtain ⟨sub,len⟩ := mem_layer.mp ha
    cases e : p a with
    | false => decide
    | true => exact (h a (List.mem_filter.mpr
        ⟨mem_layer.mpr ⟨sub.trans hs,len⟩,e⟩) sub.subset).elim
  · intro h a ha sub
    obtain ⟨ha,p1⟩ := List.mem_filter.mp ha
    obtain ⟨au,len⟩ := mem_layer.mp ha
    have p0 := h a (mem_layer.mpr ⟨same_order hu hs au sub,len⟩)
    simp [p1] at p0

theorem search_eq {u : List V} (hu : u.Nodup) (m : Nat) :
    search u m = valid u m (triples u ++ quads u) := by
  rw [generated,valid]
  apply List.filter_congr
  intro s hs
  have sub := (mem_layer.mp hs).1
  unfold avoids
  rw [List.all_append]
  change ok s = (avoids (triples u) s && avoids (quads u) s)
  rw [triples,quads,local_test hu sub,local_test hu sub,ok]

theorem distinct : lines.Nodup := by decide +kernel

theorem example_count :
    (layer lines 6).length = 8008 ∧
    (basis lines 6 (triples lines) (quads lines)).length = 108 ∧
    (ordered lines 6 (triples lines ++ quads lines)).length = 77760 := by
  rw [layer_length, (ordered_basis_count distinct 6 (triples lines) (quads lines)).1,
    basis_length, ← search_eq distinct, search_count]
  decide +kernel

end FiniteBorsuk.SixteenLines
