module

public import FiniteBorsuk.BicliqueVarietyRational

/-! The reduced bipartite incidence variety over an arbitrary infinite field.
This gives the component list also over algebraic closures. All closed and
irreducible sets below are tested on representatives, allowing only saturated
projective closed subsets in a decomposition. -/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {r d : ℕ} {s t : Set (Point K)}

def PClose (s : Set (Point K)) : Prop :=
  Saturated s ∧ Closed coord (Incident K) s

/-- The closed irreducible projective subsets of the incidence variety. -/
def Piece (s : Set (Point K)) : Prop :=
  PClose s ∧ s.Nonempty ∧ ∀ a b, PClose a → PClose b → s ⊆ a ∪ b → s ⊆ a ∨ s ⊆ b

/-- A component is maximal among closed irreducible projective subsets. -/
def Component (s : Set (Point K)) : Prop :=
  Piece s ∧ ∀ t, Piece t → s ⊆ t → t ⊆ s

theorem PClose.union (hs : PClose s) (ht : PClose t) : PClose (s ∪ t) := by
  constructor
  · rintro p q (h|h) he
    · exact Or.inl (hs.1 h he)
    · exact Or.inr (ht.1 h he)
  · refine ⟨Set.union_subset hs.2.1 ht.2.1, fun p hp hn => ?_⟩
    obtain ⟨f,hf,hfs,hpf⟩ := hs.2.2 p hp (fun h => hn (Or.inl h))
    obtain ⟨g,hg,hgt,hpg⟩ := ht.2.2 p hp (fun h => hn (Or.inr h))
    refine ⟨_,hf.mul hg,?_,mul_ne_zero hpf hpg⟩
    rintro y (h|h)
    · exact mul_eq_zero_of_left (hfs _ h) _
    · exact mul_eq_zero_of_right _ (hgt _ h)

theorem PClose.piece (hs : PClose s) (h : Irred coord s) : Piece s := by
  refine ⟨hs,h.1,?_⟩
  intro a b ha hb hsub
  by_contra! he
  obtain ⟨x,hx,hxa⟩ := Set.not_subset.mp he.1
  obtain ⟨y,hy,hyb⟩ := Set.not_subset.mp he.2
  obtain ⟨f,hf,hfa,hfx⟩ := ha.2.2 x (hs.2.1 hx) hxa
  obtain ⟨g,hg,hgb,hgy⟩ := hb.2.2 y (hs.2.1 hy) hyb
  obtain ⟨z,hz,hfz,hgz⟩ := h.2 f g hf hg ⟨x,hx,hfx⟩ ⟨y,hy,hgy⟩
  exact (hsub hz).elim (fun h => hfz (hfa z h)) (fun h => hgz (hgb z h))

theorem w_pclose (K : Type*) [Field K] (r) : PClose (W K r) :=
  ⟨w_saturated,w_closed⟩

def family (K : Type*) [Field K] (I : Finset ℕ) := {p | ∃ i ∈ I, p ∈ W K i}

theorem family_insert (K : Type*) [Field K] (i : ℕ) (I : Finset ℕ) :
    family K (insert i I) = W K i ∪ family K I := by
  ext p
  simp only [family,Set.mem_ofPred_eq,Set.mem_union,Finset.mem_insert]
  constructor
  · rintro ⟨j,rfl|h,hj⟩
    · exact Or.inl hj
    · exact Or.inr ⟨j,h,hj⟩
  · rintro (h|⟨j,h,hj⟩)
    · exact ⟨i,Or.inl rfl,h⟩
    · exact ⟨j,Or.inr h,hj⟩

theorem family_closed (K : Type*) [Field K] (I : Finset ℕ) : PClose (family K I) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : family K ∅ = ∅ := by ext; simp [family]
    rw [he]
    exact ⟨fun _ _ h => h.elim, Set.empty_subset _, fun x _ _ =>
      ⟨_,.const 1,fun _ h => h.elim,one_ne_zero⟩⟩
  | @insert i I _ ih =>
    rw [family_insert]
    exact (w_pclose K i).union ih

theorem Piece.subset_W (hs : Piece s) : ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ s ⊆ W K r := by
  have aux (I : Finset ℕ) (h : s ⊆ family K I) : ∃ i ∈ I, s ⊆ W K i := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hs.2.1
      obtain ⟨i,hi,_⟩ := h hx
      exact (Finset.notMem_empty i hi).elim
    | @insert i I _ ih =>
      rw [family_insert] at h
      rcases hs.2.2 _ _ (w_pclose K i) (family_closed K I) h with h|h
      · exact ⟨i,Finset.mem_insert_self _ _,h⟩
      · obtain ⟨j,hj,h'⟩ := ih h
        exact ⟨j,Finset.mem_insert_of_mem hj,h'⟩
  obtain ⟨i,hi,h⟩ := aux (Finset.Icc 1 8) (by
    intro p hp
    obtain ⟨i,h1,h8,he⟩ := incident_iff.mp (hs.1.2.1 hp)
    exact ⟨i,Finset.mem_Icc.mpr ⟨h1,h8⟩,he⟩)
  exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,h⟩

def Full (K : Type*) [Field K] (r : ℕ) :=
  {p : Point K | p ∈ W K r ∧ p.1.rank = r ∧ p.2.rank = 9-r}

theorem full_nonempty (K : Type*) [Field K] (hr : 1 ≤ r) (hr' : r ≤ 8) :
    (Full K r).Nonempty := by
  obtain ⟨T⟩ := Plan.exists_plan K hr hr'
  exact ⟨_,T.build_mem 0,T.ranks (T.maps T.zero_mem)⟩

/-- On the full-rank locus the intermediate plane is exactly the
column space of X, so the plane-choice projection has a single lift. -/
theorem full_plane {p : Point K} (h : p ∈ Full K r)
    (L : Submodule K (Fin 9 → K)) :
    (p.1.mulVecLin.range ≤ L ∧ L ≤ p.2ᵀ.mulVecLin.ker ∧ Module.finrank K L = r) ↔
      L = p.1.mulVecLin.range := by
  constructor
  · rintro ⟨hs,_,hd⟩
    exact (Submodule.eq_of_le_of_finrank_le hs (hd.le.trans h.2.1.ge)).symm
  · rintro rfl
    exact ⟨le_rfl,range_ker.mpr h.1.1.2,h.2.1⟩

theorem full_unique {p : Point K} (h : p ∈ Full K r) (he : p ∈ W K d) : d = r := by
  have hy := rank_pos (he.1.1.2 0)
  have h1 := h.2.1
  have h2 := h.2.2
  have h3 := he.2.1
  have h4 := he.2.2
  omega

theorem w_exclusive (hr : 1 ≤ r) (hr' : r ≤ 8) (h : W K r ⊆ W K d) : d = r := by
  obtain ⟨p,hp⟩ := full_nonempty K hr hr'
  exact full_unique hp (h hp.1)

theorem w_piece [Infinite K] (hr : 1 ≤ r) (hr' : r ≤ 8) : Piece (W K r) := by
  obtain ⟨p,hp⟩ := full_nonempty K hr hr'
  exact (w_pclose K r).piece (w_irred (by omega) ⟨p,hp.1⟩)

theorem full_open_dense [Infinite K] (hr : 1 ≤ r) (hr' : r ≤ 8) :
    OpenDense coord (W K r) (Full K r) := by
  have h := w_piece (K:=K) hr hr'
  apply (w_irred (by omega : r ≤ 9) h.2.1).open_dense (fun x hx => hx.1)
    (full_nonempty K hr hr')
  refine ⟨fun x hx => hx.1, fun p hp hn => ?_⟩
  have hf : p ∈ Full K r := by by_contra he; exact hn ⟨hp,he⟩
  obtain ⟨f,hf',hfx,hpf⟩ := separate_rank (p:=p) (r:=r-1) poly_left
    (show r-1 < p.1.rank by rw [hf.2.1];omega)
  obtain ⟨g,hg',hgy,hpg⟩ := separate_rank (p:=p) (r:=9-r-1) poly_right
    (show 9-r-1 < p.2.rank by rw [hf.2.2];omega)
  refine ⟨_,hf'.mul hg',fun z hz => ?_,mul_ne_zero hpf hpg⟩
  have hx := hz.1.2.1
  have hy := hz.1.2.2
  by_cases he : z.1.rank = r
  · have ne : z.2.rank ≠ 9-r := fun h => hz.2 ⟨hz.1,he,h⟩
    exact mul_eq_zero_of_right _ (hgy z (show z.2.rank ≤ 9-r-1 by omega))
  · exact mul_eq_zero_of_left (hfx z (show z.1.rank ≤ r-1 by omega)) _

theorem w_component [Infinite K] (hr : 1 ≤ r) (hr' : r ≤ 8) : Component (W K r) := by
  refine ⟨w_piece hr hr', fun t ht h => ?_⟩
  obtain ⟨d,_,_,hd⟩ := ht.subset_W
  rw [w_exclusive hr hr' (h.trans hd)] at hd
  exact hd

/-- The exhaustive component list. The eight entries are distinct by
`w_exclusive`. The same statement over any infinite field extension gives
geometric irreducibility, and the charts are defined over the ground field. -/
theorem component_iff [Infinite K] : Component s ↔ ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ s = W K r := by
  constructor
  · intro h
    obtain ⟨r,h1,h8,hr⟩ := h.1.subset_W
    exact ⟨r,h1,h8,Set.Subset.antisymm hr (h.2 _ (w_piece h1 h8) hr)⟩
  · rintro ⟨r,h1,h8,rfl⟩
    exact w_component h1 h8

/-- The component family is indexed without repetitions by 1 through 8. -/
def components (K : Type*) [Field K] [Infinite K] :
    Fin 8 ≃ {s : Set (Point K) // Component s} := by
  let f (i : Fin 8) : {s : Set (Point K) // Component s} :=
    ⟨W K (i.val+1), w_component (by omega) (by omega)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j e
    have he : W K (i.val+1) = W K (j.val+1) := congrArg Subtype.val e
    have := w_exclusive (by omega) (by omega) he.le
    exact Fin.ext (by omega)
  · rintro ⟨s,hs⟩
    obtain ⟨r,hr,hr',rfl⟩ := component_iff.mp hs
    refine ⟨⟨r-1,by omega⟩,Subtype.ext ?_⟩
    change W K (r-1+1) = W K r
    rw [Nat.sub_add_cancel hr]

/-- All eight components have a dense open rational graph chart of the
stated dimension, and each full-rank stratum is dense open and exclusive. -/
theorem incidence_variety (K : Type*) [Field K] [Infinite K] (hr : 1 ≤ r) (hr' : r ≤ 8) :
    Component (W K r) ∧ RationalDimension K (W K r) (70+r*(9-r)) ∧
    OpenDense coord (W K r) (Full K r) ∧
    (∀ p ∈ Full K r, ∀ d, p ∈ W K d → d = r) :=
  ⟨w_component hr hr', rational_dimension K hr hr', full_open_dense hr hr',
    fun _ hp _ hd => full_unique hp hd⟩

end Biclique.Variety
