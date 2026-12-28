import PointCount.Rational

/-!
Exact membership in the ordered sample. The stored forbidden supports have
ambient order, while the witnesses to the geometric tests may be listed in
any order. Distinct indices on opposite sides of a biclique are required,
with no restriction on dot products within either side.
-/

namespace PointCount

open Configuration BooleanCount

variable {α : Type}

private theorem prod_zero_of_member {s : List Int} (h : 0 ∈ s) : s.prod = 0 := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [List.prod_cons, Int.mul_eq_zero]
    rcases List.mem_cons.mp h with eq | mem
    · exact .inl eq.symm
    · exact .inr (ih mem)

/-- The incidence product of a list of distinct labels vanishes exactly
when two different labels in it have perpendicular representatives. -/
theorem incidence_zero_iff (v : α → Vector9) {s : List α} (nd : s.Nodup) :
    incidence v s = 0 ↔ ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dot (v i) (v j) = 0 := by
  refine ⟨perpendicular_pair v s nd, ?_⟩
  induction s with
  | nil => simp
  | cons a s ih =>
    rintro ⟨i,hi,j,hj,ne,h⟩
    rw [incidence, Int.mul_eq_zero]
    rcases List.mem_cons.mp hi with rfl | hi₁
    · have mem := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      exact .inl (prod_zero_of_member (List.mem_map.mpr ⟨j,mem,by simp [h]⟩))
    rcases List.mem_cons.mp hj with rfl | hj₁
    · have e : dot (v j) (v i) = 0 := by
        rw [show dot (v j) (v i) = dot (v i) (v j) by simp only [dot, Int.mul_comm], h]
      exact .inl (prod_zero_of_member (List.mem_map.mpr ⟨i,hi₁,by simp [e]⟩))
    exact .inr (ih (List.nodup_cons.mp nd).2 ⟨i,hi₁,j,hj₁,ne,h⟩)

variable [DecidableEq α] {u t : List α} {v : α → Vector9} {m : Nat}

/-- Equivalence for the first family of forbidden supports, independent of
any choice of order on the k-subsets tested. -/
theorem independent_equation_iff (hu : u.Nodup) (sub : t ⊆ u) :
    equation (independentSets u v m) t = 0 ↔
      ∀ s : List α, s ⊆ t → s.Nodup → s.length = (m+44)/45 →
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dot (v i) (v j) = 0 := by
  classical
  rw [equation_zero, avoids_iff]
  constructor
  · intro ok s st nd len
    apply (incidence_zero_iff v nd).mp
    apply Classical.byContradiction
    intro nonzero
    have p := canonical_perm hu nd (st.trans sub)
    exact ok (canonical u s) (List.mem_filter.mpr
      ⟨mem_layer.mpr ⟨List.filter_sublist, p.length_eq.trans len⟩,
        decide_eq_true ⟨s,p,nonzero⟩⟩) (p.subset.trans st)
  · intro ok a ha at'
    obtain ⟨hl,hf⟩ := List.mem_filter.mp ha
    obtain ⟨ss,len⟩ := mem_layer.mp hl
    obtain ⟨s,p,nonzero⟩ := of_decide_eq_true hf
    have nd := p.nodup (ss.nodup hu)
    exact nonzero ((incidence_zero_iff v nd).mpr
      (ok s (p.symm.subset.trans at') nd (p.length_eq.symm.trans len)))

/-- The second equation checks all splits of each size-20 support. -/
theorem biclique_equation_iff (hu : u.Nodup) (sub : t ⊆ u) :
    equation (bicliques u v) t = 0 ↔
      ∀ a b : List α, a ++ b ⊆ t → (a ++ b).Nodup → a.length = 10 → b.length = 10 →
        ∃ i ∈ a, ∃ j ∈ b, dot (v i) (v j) ≠ 0 := by
  classical
  rw [equation_zero, avoids_iff]
  constructor
  · intro ok a b st nd la lb
    apply Classical.byContradiction
    intro none
    have p := canonical_perm hu nd (st.trans sub)
    apply ok (canonical u (a ++ b)) _ (p.subset.trans st)
    apply List.mem_filter.mpr
    refine ⟨mem_layer.mpr ⟨List.filter_sublist,?_⟩, decide_eq_true ⟨a,b,p,la,lb,?_⟩⟩
    · rw [p.length_eq, List.length_append, la, lb]
    · intro i hi j hj
      exact Classical.byContradiction (fun ne => none ⟨i,hi,j,hj,ne⟩)
  · intro ok s hs st
    obtain ⟨hl,hf⟩ := List.mem_filter.mp hs
    obtain ⟨a,b,p,la,lb,all⟩ := of_decide_eq_true hf
    have nd := p.nodup ((mem_layer.mp hl).1.nodup hu)
    obtain ⟨i,hi,j,hj,ne⟩ := ok a b (p.symm.subset.trans st) nd la lb
    exact ne (all i hi j hj)

/-- An ordered tuple is counted if and only if it has the requested length,
has distinct entries from u, and passes both geometric subset tests. -/
theorem mem_tuples_iff (hu : u.Nodup) :
    t ∈ tuples u v m ↔
      t.Nodup ∧ t.length = m ∧ t ⊆ u ∧
      (∀ s : List α, s ⊆ t → s.Nodup → s.length = (m+44)/45 →
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dot (v i) (v j) = 0) ∧
      (∀ a b : List α, a ++ b ⊆ t → (a ++ b).Nodup → a.length = 10 → b.length = 10 →
        ∃ i ∈ a, ∃ j ∈ b, dot (v i) (v j) ≠ 0) := by
  rw [tuples, mem_ordered hu]
  constructor
  · rintro ⟨nd,len,sub,h₁,h₂⟩
    exact ⟨nd,len,sub,(independent_equation_iff hu sub).mp h₁,
      (biclique_equation_iff hu sub).mp h₂⟩
  · rintro ⟨nd,len,sub,h₁,h₂⟩
    exact ⟨nd,len,sub,(independent_equation_iff hu sub).mpr h₁,
      (biclique_equation_iff hu sub).mpr h₂⟩

/-- Equivalent tests with each subset listed only once, in the order of t.
The two sides of a cross test may be interleaved in t. -/
theorem mem_tuples_sublist_iff (hu : u.Nodup) :
    t ∈ tuples u v m ↔
      t.Nodup ∧ t.length = m ∧ t ⊆ u ∧
      (∀ s : List α, s.Sublist t → s.length = (m+44)/45 →
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dot (v i) (v j) = 0) ∧
      (∀ a b : List α, a.Sublist t → b.Sublist t → (a ++ b).Nodup →
        a.length = 10 → b.length = 10 → ∃ i ∈ a, ∃ j ∈ b, dot (v i) (v j) ≠ 0) := by
  rw [mem_tuples_iff hu]
  constructor
  · rintro ⟨nd,len,sub,h₁,h₂⟩
    refine ⟨nd,len,sub,fun s hs => h₁ s hs.subset (hs.nodup nd),?_⟩
    intro a b ha hb
    apply h₂ a b
    intro i hi
    exact (List.mem_append.mp hi).elim (fun h => ha.subset h) (fun h => hb.subset h)
  · rintro ⟨nd,len,sub,h₁,h₂⟩
    refine ⟨nd,len,sub,?_,?_⟩
    · intro s hs ns size
      have p := canonical_perm nd ns hs
      obtain ⟨i,hi,j,hj,ne,h⟩ := h₁ (canonical t s) List.filter_sublist (p.length_eq.trans size)
      exact ⟨i,p.subset hi,j,p.subset hj,ne,h⟩
    · intro a b hab nab la lb
      have pa := canonical_perm nd (List.nodup_append.mp nab).1
        ((List.subset_append_left a b).trans hab)
      have pb := canonical_perm nd (List.nodup_append.mp nab).2.1
        ((List.subset_append_right a b).trans hab)
      obtain ⟨i,hi,j,hj,ne⟩ := h₂ (canonical t a) (canonical t b)
        List.filter_sublist List.filter_sublist ((pa.append pb).symm.nodup nab)
        (pa.length_eq.trans la) (pb.length_eq.trans lb)
      exact ⟨i,pa.subset hi,j,pb.subset hj,ne⟩

/-- All three polynomial tests in the manuscript, with indices interpreted
as positions of the ordered tuple. Separation itself detects repetitions.
No size estimates or lower bound on m are needed for this equivalence. -/
theorem mem_tuples_polynomial_iff (hu : u.Nodup) (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j)) :
    t ∈ tuples u v m ↔
      t.length = m ∧ t ⊆ u ∧
      separation (v ∘ t.get) (List.finRange t.length) ≠ 0 ∧
      (∀ s : List (Fin t.length), s.Sublist (List.finRange t.length) →
        s.length = (m+44)/45 → incidence (v ∘ t.get) s = 0) ∧
      (∀ a b, TenEach a b → clearedCross (v ∘ t.get) a b ≠ 0) := by
  have recover : (List.finRange t.length).map t.get = t := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  have image {s : List (Fin t.length)} (ss : s.Sublist (List.finRange t.length)) :
      (s.map t.get).Sublist t := by
    have h := ss.map t.get
    rw [recover] at h
    exact h
  have liftSub {a : List α} (ha : a.Sublist t) :
      ∃ s : List (Fin t.length), s.Sublist (List.finRange t.length) ∧ a = s.map t.get := by
    apply List.sublist_map_iff.mp
    rw [recover]
    exact ha
  have imageND {s : List (Fin t.length)}
      (inj : ∀ i j, t.get i = t.get j → i = j) (hs : s.Nodup) :
      (s.map t.get).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) hs
  have pairTest (s : List (Fin t.length)) :
      incidence v (s.map t.get) = incidence (v ∘ t.get) s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp [incidence, ih, Function.comp_def]
  constructor
  · intro mem
    obtain ⟨nd,len,sub,h₁,h₂⟩ := (mem_tuples_iff hu).mp mem
    have nonzero (i : Fin t.length) : (v ∘ t.get) i ≠ fun _ => 0 := nz _ (sub (t.get_mem i))
    have inj (i j : Fin t.length) (eq : t.get i = t.get j) : i = j :=
      Fin.ext ((List.Nodup.getElem_inj nd).mp eq)
    refine ⟨len,sub,(separation_iff _ nonzero).mpr ?_,?_,?_⟩
    · intro i j ne
      exact sep _ (sub (t.get_mem i)) _ (sub (t.get_mem j)) (fun eq => ne (inj _ _ eq))
    · intro s ss size
      rw [← pairTest]
      have p := image ss
      exact (incidence_zero_iff v (p.nodup nd)).mpr
        (h₁ _ p.subset (p.nodup nd) ((List.length_map t.get).trans size))
    · rintro a b ⟨la,lb,nab⟩ zero
      have ab : (a ++ b).map t.get ⊆ t := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact t.get_mem i
      have nab' := imageND inj nab
      rw [List.map_append] at ab nab'
      obtain ⟨i,hi,j,hj,ne⟩ := h₂ _ _ ab nab'
        ((List.length_map t.get).trans la) ((List.length_map t.get).trans lb)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
      exact ne ((clearedCross_zero_iff _ nonzero a b).mp zero r hr s hs)
  · rintro ⟨len,sub,distinct,equations,cross⟩
    have nonzero (i : Fin t.length) : (v ∘ t.get) i ≠ fun _ => 0 := nz _ (sub (t.get_mem i))
    have inj (i j : Fin t.length) (eq : t.get i = t.get j) : i = j := by
      apply Classical.byContradiction
      intro ne
      apply (separation_iff _ nonzero).mp distinct i j ne
      exact ⟨1,1,by decide,by decide,fun a => by simp only [Function.comp_apply,eq]⟩
    have nd := imageND inj (List.nodup_finRange t.length)
    rw [recover] at nd
    apply (mem_tuples_sublist_iff hu).mpr
    refine ⟨nd,len,sub,?_,?_⟩
    · intro a ha size
      obtain ⟨s,ss,rfl⟩ := liftSub ha
      rw [List.length_map] at size
      apply (incidence_zero_iff v (ha.nodup nd)).mp
      rw [pairTest, equations s ss size]
    · intro a b ha hb nab la lb
      obtain ⟨r,_,rfl⟩ := liftSub ha
      obtain ⟨s,_,rfl⟩ := liftSub hb
      rw [List.length_map] at la lb
      rw [← List.map_append, List.nodup_iff_pairwise_ne, List.pairwise_map] at nab
      have nrs : (r ++ s).Nodup :=
        List.Pairwise.imp (fun ne eq => ne (congrArg t.get eq)) nab
      apply Classical.byContradiction
      intro none
      apply cross r s ⟨la,lb,nrs⟩
      apply (clearedCross_zero_iff _ nonzero r s).mpr
      intro i hi j hj
      exact Classical.byContradiction (fun ne => none
        ⟨_,List.mem_map_of_mem hi,_,List.mem_map_of_mem hj,ne⟩)

end PointCount
