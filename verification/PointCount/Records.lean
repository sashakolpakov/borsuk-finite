import PointCount.Rational

/-!
Record construction for the independent-set events in the selection argument.
The algorithm takes the first pivot of largest closed neighborhood in the
current list. A selected pivot deletes its whole closed neighborhood, while
an unselected pivot deletes only itself. The proof counts deletions and
shows that replay with the ambient-order record recovers the final list.
-/

namespace PointCount.Records

open BooleanCount Configuration

variable {α : Type}

/-- Ordered pairs in the induced graph, each counted in its own direction. -/
def orderedPairs (edge : α → α → Bool) (C : List α) : Nat :=
  (C.map fun x => (C.filter (edge x)).length).sum

def Independent (edge : α → α → Bool) (I : List α) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → edge x y = false

variable [DecidableEq α]

/-- Number of vertices removed if x is recorded, including x. -/
def degree (edge : α → α → Bool) (C : List α) (x : α) : Nat :=
  (C.filter (fun y => decide (x = y) || edge x y)).length

def MaxDegree (edge : α → α → Bool) (u : List α) (t d : Nat) : Prop :=
  ∀ C : List α, C.Sublist u → t ≤ C.length → ∃ x ∈ C, d ≤ degree edge C x

private theorem raw_degree_le (edge : α → α → Bool) (C : List α) (x : α) :
    (C.filter (edge x)).length ≤ degree edge C x := by
  let p := fun y => decide (x = y) || edge x y
  have eq : (C.filter p).filter (edge x) = C.filter (edge x) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    cases h : edge x y <;> simp [p, h]
  rw [← eq]
  exact List.length_filter_le _ _

omit [DecidableEq α] in
private theorem sum_le (f : α → Nat) (C : List α) (b : Nat)
    (bound : ∀ x ∈ C, f x ≤ b) : (C.map f).sum ≤ b * C.length := by
  induction C with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))) (bound x (by simp))

/-- The uniform edge lower bound yields a large pivot in each induced graph. -/
theorem maxDegree_of_pairs (edge : α → α → Bool) {u : List α} {t d : Nat}
    (ht : 0 < t)
    (dense : ∀ C : List α, C.Sublist u → t ≤ C.length → d * u.length ≤ orderedPairs edge C) :
    MaxDegree edge u t d := by
  intro C sub big
  have pos := Nat.lt_of_lt_of_le ht big
  let x := C.maxOn (degree edge C) (List.length_pos_iff.mp pos)
  refine ⟨x, List.maxOn_mem, Nat.le_of_mul_le_mul_right ?_ pos⟩
  calc
    d * C.length ≤ d * u.length := Nat.mul_le_mul_left _ sub.length_le
    _ ≤ orderedPairs edge C := dense C sub big
    _ ≤ degree edge C x * C.length := sum_le _ C _ (fun y hy =>
      Nat.le_trans (raw_degree_le edge C y) (List.le_apply_maxOn_of_mem hy))

private def step (edge : α → α → Bool) (I C : List α) (x : α) : List α :=
  C.filter (fun y => !(decide (x = y) || (decide (x ∈ I) && edge x y)))

private theorem step_lt (edge : α → α → Bool) (I C : List α) {x : α} (hx : x ∈ C) :
    (step edge I C x).length < C.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp⟩

private theorem step_not_mem (edge : α → α → Bool) (I C : List α) (x : α) :
    x ∉ step edge I C x := by simp [step]

private theorem recorded_drop (edge : α → α → Bool) (I C : List α) {x : α} (hx : x ∈ I) :
    degree edge C x + (step edge I C x).length = C.length := by
  simpa only [degree, step, decide_eq_true hx, Bool.true_and, List.length_append] using
    (List.filter_append_perm (fun y => decide (x = y) || edge x y) C).length_eq

/-- One unit of fuel per pivot suffices because every step deletes its pivot. -/
private def scan (edge : α → α → Bool) (t : Nat) (I : List α) : Nat → List α → List α
  | 0, C => C
  | fuel + 1, C =>
    if h : C ≠ [] ∧ t ≤ C.length then
      let x := C.maxOn (degree edge C) h.1
      scan edge t I fuel (step edge I C x)
    else C

private theorem scan_sublist (edge : α → α → Bool) (t : Nat) (I : List α)
    (fuel : Nat) (C : List α) : (scan edge t I fuel C).Sublist C := by
  induction fuel generalizing C with
  | zero => exact List.Sublist.refl _
  | succ fuel ih =>
    rw [scan]
    split
    · exact (ih _).trans List.filter_sublist
    · exact List.Sublist.refl _

private theorem scan_lt (edge : α → α → Bool) {t : Nat} (ht : 0 < t) (I : List α)
    (fuel : Nat) (C : List α) (len : C.length ≤ fuel) : (scan edge t I fuel C).length < t := by
  induction fuel generalizing C with
  | zero => rw [scan]; omega
  | succ fuel ih =>
    rw [scan]
    split
    · apply ih
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (step_lt edge I C List.maxOn_mem) len)
    · rename_i h
      exact Nat.not_le.mp (fun big => h ⟨List.length_pos_iff.mp (Nat.lt_of_lt_of_le ht big), big⟩)

/-- Replay from a proposed record. Removing any unused entries also makes
the residual disjoint from a proposed record that could never be produced. -/
def residual (edge : α → α → Bool) (t : Nat) (u F : List α) : List α :=
  (scan edge t F u.length u).filter (fun y => decide (y ∉ F))

theorem residual_sublist (edge : α → α → Bool) (t : Nat) (u F : List α) :
    (residual edge t u F).Sublist u :=
  List.filter_sublist.trans (scan_sublist edge t F u.length u)

theorem residual_lt (edge : α → α → Bool) {t : Nat} (ht : 0 < t) (u F : List α) :
    (residual edge t u F).length < t :=
  Nat.lt_of_le_of_lt (List.length_filter_le _ _) (scan_lt edge ht F _ u (Nat.le_refl _))

theorem residual_disjoint (edge : α → α → Bool) (t : Nat) (u F : List α) :
    ∀ y ∈ residual edge t u F, y ∉ F := by
  intro y h
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- The deleted members of I, in the order of the current list C. -/
private def deleted (I C final : List α) : List α :=
  C.filter (fun y => decide (y ∈ I ∧ y ∉ final))

private theorem mem_deleted {I C final : List α} {y : α} :
    y ∈ deleted I C final ↔ y ∈ C ∧ y ∈ I ∧ y ∉ final := by
  simp only [deleted, List.mem_filter, decide_eq_true_eq]

/-- For an independent I these are precisely the pivots at which the
algorithm received a positive answer. -/
def record (edge : α → α → Bool) (t : Nat) (u I : List α) : List α :=
  deleted I u (scan edge t I u.length u)

theorem record_sublist (edge : α → α → Bool) (t : Nat) (u I : List α) :
    (record edge t u I).Sublist u := List.filter_sublist

theorem record_subset (edge : α → α → Bool) (t : Nat) (u I : List α) :
    record edge t u I ⊆ I := by
  intro y hy
  exact (mem_deleted.mp hy).2.1

/-- At each pivot a positive answer puts the pivot in the deleted list.
An intermediate query list between that list and I therefore gives the
same response. This invariant is inherited by the smaller vertex list. -/
private theorem replay (edge : α → α → Bool) (t : Nat) (I F : List α) (fuel : Nat)
    (C : List α) (sub : F ⊆ I)
    (contains : deleted I C (scan edge t I fuel C) ⊆ F) :
    scan edge t F fuel C = scan edge t I fuel C := by
  induction fuel generalizing C with
  | zero => rfl
  | succ fuel ih =>
    rw [scan] at contains
    rw [scan, scan]
    by_cases h : C ≠ [] ∧ t ≤ C.length
    · rw [dite_eq_left h, dite_eq_left h]
      rw [dite_eq_left h] at contains
      let x := C.maxOn (degree edge C) h.1
      have agree : x ∈ F ↔ x ∈ I := by
        refine ⟨fun hx => sub hx, fun hx => contains (mem_deleted.mpr ⟨List.maxOn_mem, hx, ?_⟩)⟩
        intro mem
        exact step_not_mem edge I C x ((scan_sublist edge t I fuel _).subset mem)
      have same : step edge F C x = step edge I C x := by simp only [step, agree]
      change scan edge t F fuel (step edge F C x) = scan edge t I fuel (step edge I C x)
      rw [same]
      apply ih
      intro y hy
      obtain ⟨mem, rest⟩ := mem_deleted.mp hy
      exact contains (mem_deleted.mpr ⟨(List.mem_filter.mp mem).1, rest⟩)
    · rw [dite_eq_right h, dite_eq_right h]

private theorem recover (edge : α → α → Bool) (t : Nat) (u I : List α) :
    residual edge t u (record edge t u I) = scan edge t I u.length u := by
  rw [residual, replay edge t I _ _ u (record_subset edge t u I) (List.Subset.refl _)]
  apply List.filter_eq_self.mpr
  intro y hy
  exact decide_eq_true (fun h => (mem_deleted.mp h).2.2 hy)

/-- All the missing members of I can be recovered from the record and a
fixed residual list determined by that record alone. -/
theorem record_cover (edge : α → α → Bool) (t : Nat) (u I : List α) (sub : I ⊆ u) :
    I ⊆ record edge t u I ++ residual edge t u (record edge t u I) := by
  rw [recover]
  intro y hy
  apply List.mem_append.mpr
  by_cases h : y ∈ scan edge t I u.length u
  · exact .inr h
  · exact .inl (mem_deleted.mpr ⟨sub hy, hy, h⟩)

/-- Deleting a selected pivot never deletes a second member of I.
Consequently at most one new record entry is charged for the d deletions. -/
private theorem step_bound {edge : α → α → Bool} {I C : List α} (nd : C.Nodup)
    (indep : Independent edge I) (x : α) {d : Nat} (large : d ≤ degree edge C x)
    (final : List α) :
    d * (deleted I C final).length + (step edge I C x).length ≤
      C.length + d * (deleted I (step edge I C x) final).length := by
  have uniq : (deleted I C final).Nodup := List.filter_sublist.nodup nd
  by_cases hx : x ∈ I
  · have sub : deleted I C final ⊆ x :: deleted I (step edge I C x) final := by
      intro y hy
      obtain ⟨mem, inI, out⟩ := mem_deleted.mp hy
      apply List.mem_cons.mpr
      by_cases eq : y = x
      · exact .inl eq
      · refine .inr (mem_deleted.mpr ⟨?_, inI, out⟩)
        exact List.mem_filter.mpr ⟨mem, by simp [Ne.symm eq, indep x hx y inI (Ne.symm eq)]⟩
    have bound := Nat.mul_le_mul_left d (uniq.length_le_of_subset sub)
    rw [List.length_cons, Nat.mul_succ] at bound
    have drop := recorded_drop edge I C hx
    omega
  · have sub : deleted I C final ⊆ deleted I (step edge I C x) final := by
      intro y hy
      obtain ⟨mem, inI, out⟩ := mem_deleted.mp hy
      have ne : x ≠ y := fun h => hx (h.symm ▸ inI)
      exact mem_deleted.mpr ⟨List.mem_filter.mpr ⟨mem, by simp [ne, hx]⟩, inI, out⟩
    have bound := Nat.mul_le_mul_left d (uniq.length_le_of_subset sub)
    have drop : (step edge I C x).length ≤ C.length := List.length_filter_le _ _
    omega

private theorem deleted_self (I C : List α) : deleted I C C = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨mem, _, out⟩ := mem_deleted.mp hy
  exact out mem

private theorem scan_bound {edge : α → α → Bool} {u I : List α} (hu : u.Nodup)
    {t d : Nat} (degreeBound : MaxDegree edge u t d) (indep : Independent edge I)
    (fuel : Nat) (C : List α) (sub : C.Sublist u) :
    d * (deleted I C (scan edge t I fuel C)).length +
      (scan edge t I fuel C).length ≤ C.length := by
  induction fuel generalizing C with
  | zero => simp [scan, deleted_self]
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i h
      let x := C.maxOn (degree edge C) h.1
      obtain ⟨z, hz, large⟩ := degreeBound C sub h.2
      have max : d ≤ degree edge C x := Nat.le_trans large (List.le_apply_maxOn_of_mem hz)
      let next := step edge I C x
      let final := scan edge t I fuel next
      have charge := step_bound (sub.nodup hu) indep x max final
      have rest := ih next (List.filter_sublist.trans sub)
      change d * (deleted I C final).length + next.length ≤
        C.length + d * (deleted I next final).length at charge
      change d * (deleted I next final).length + final.length ≤ next.length at rest
      change d * (deleted I C final).length + final.length ≤ C.length
      omega
    · simp [deleted_self]

theorem record_bound {edge : α → α → Bool} {u I : List α} (hu : u.Nodup)
    {t d : Nat} (degreeBound : MaxDegree edge u t d) (indep : Independent edge I) :
    d * (record edge t u I).length + (residual edge t u (record edge t u I)).length ≤ u.length := by
  rw [recover]
  exact scan_bound hu degreeBound indep _ _ (.refl _)

theorem record_length_le {edge : α → α → Bool} {u I : List α} (hu : u.Nodup)
    {t d r : Nat} (degreeBound : MaxDegree edge u t d) (budget : u.length < d * (r+1))
    (indep : Independent edge I) : (record edge t u I).length ≤ r := by
  have h := record_bound hu degreeBound indep
  have sm : d * (record edge t u I).length < d * (r+1) := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left sm)

/-- The record is also a sublist of I when I is presented in ambient order. -/
theorem record_sublist_input (edge : α → α → Bool) (t : Nat) {u I : List α}
    (hu : u.Nodup) (sub : I.Sublist u) : (record edge t u I).Sublist I := by
  let p := fun y => decide (y ∈ I ∧ y ∉ scan edge t I u.length u)
  have h := sub.filter p
  have rev : record edge t u I ⊆ I.filter p := by
    intro y hy
    exact List.mem_filter.mpr ⟨(mem_deleted.mp hy).2.1, (List.mem_filter.mp hy).2⟩
  have le := ((record_sublist edge t u I).nodup hu).length_le_of_subset rev
  have eq : I.filter p = record edge t u I := h.eq_of_length (Nat.le_antisymm h.length_le le)
  rw [← eq]
  exact List.filter_sublist

/-- The deterministic pair of lists satisfies the full record specification. -/
theorem record_spec {edge : α → α → Bool} {u I : List α} (hu : u.Nodup)
    {t d r : Nat} (ht : 0 < t) (degreeBound : MaxDegree edge u t d)
    (budget : u.length < d * (r+1)) (sub : I.Sublist u) (indep : Independent edge I) :
    let F := record edge t u I
    let C := residual edge t u F
    F.Sublist I ∧ F.Sublist u ∧ F.length ≤ r ∧ C.Sublist u ∧ C.length < t ∧
      (∀ x ∈ C, x ∉ F) ∧ I ⊆ F ++ C := by
  exact ⟨record_sublist_input edge t hu sub, record_sublist edge t u I,
    record_length_le hu degreeBound budget indep, residual_sublist edge t u _,
    residual_lt edge ht u _, residual_disjoint edge t u _, record_cover edge t u I sub.subset⟩

/-- Record event for a size-k independent set. It requires the entire record
and at least k − |F| further points in the recovered residual list. -/
def event (k : Nat) (F C s : List α) : Bool :=
  decide (F ⊆ s ∧ k ≤ F.length + (canonical s C).length)

/-- One event for every potential record of size at most r. -/
def events (edge : α → α → Bool) (t k r : Nat) (u : List α) : List (List α → Bool) :=
  ((List.range (r+1)).flatMap (layer u)).map (fun F => event k F (residual edge t u F))

theorem mem_events {edge : α → α → Bool} {t k r : Nat} {u : List α} {e : List α → Bool} :
    e ∈ events edge t k r u ↔
      ∃ F : List α, F.Sublist u ∧ F.length ≤ r ∧ event k F (residual edge t u F) = e := by
  constructor
  · intro he
    obtain ⟨F, hF, eq⟩ := List.mem_map.mp he
    obtain ⟨j, hj, mem⟩ := List.mem_flatMap.mp hF
    obtain ⟨sub, len⟩ := mem_layer.mp mem
    exact ⟨F, sub, len.symm ▸ Nat.le_of_lt_succ (List.mem_range.mp hj), eq⟩
  · rintro ⟨F, sub, size, rfl⟩
    exact List.mem_map.mpr ⟨F, List.mem_flatMap.mpr
      ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le size), mem_layer.mpr ⟨sub, rfl⟩⟩, rfl⟩

private theorem choose_le_power (n k : Nat) : choose n k ≤ n^k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [choose]
      calc
        _ ≤ n^(k+1) + n^k := Nat.add_le_add (ih _) (ih _)
        _ = n^k * (n+1) := by rw [Nat.pow_succ, Nat.mul_succ]
        _ ≤ (n+1)^k * (n+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
        _ = _ := (Nat.pow_succ _ _).symm

omit [DecidableEq α] in
private theorem index_count (u : List α) (r : Nat) :
    ((List.range (r+1)).flatMap (layer u)).length ≤ (u.length + 1)^r := by
  induction r with
  | zero => simp [List.range_succ, layer]
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      layer_length]
    have bound := Nat.le_trans (choose_le_power u.length (r+1))
      (show u.length^(r+1) ≤ (u.length+1)^r * u.length by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    rw [Nat.pow_succ, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add bound ih

theorem events_length_le_sharp (edge : α → α → Bool) (t k r : Nat) (u : List α) :
    (events edge t k r u).length ≤ (u.length + 1)^r := by
  rw [events, List.length_map]
  exact index_count u r

theorem events_length_le (edge : α → α → Bool) (t k r : Nat) (u : List α) :
    (events edge t k r u).length ≤ (u.length + 1)^(r+1) := by
  exact Nat.le_trans (events_length_le_sharp edge t k r u)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

/-- Coverage for an arbitrary directed graph. Only independence of the
forbidden supports and the degree lower bound on large lists enter. -/
theorem covered_of_independent {u : List α} (hu : u.Nodup) {edge : α → α → Bool}
    {m t k d r : Nat} (degreeBound : MaxDegree edge u t d) (budget : u.length < d * (r+1))
    {fs : List (List α)} (supports : ∀ I ∈ fs, I.Sublist u ∧ I.length = k ∧ Independent edge I) :
    Covered u m fs (events edge t k r u) := by
  intro s _ I hI incl
  obtain ⟨sub, len, indep⟩ := supports I hI
  let F := record edge t u I
  let C := residual edge t u F
  refine ⟨event k F C, mem_events.mpr ⟨F, record_sublist _ _ _ _,
    record_length_le hu degreeBound budget indep, rfl⟩, decide_eq_true ⟨?_, ?_⟩⟩
  · exact (record_subset _ _ _ _).trans incl
  · have h : I ⊆ F ++ canonical s C := by
      intro y hy
      rcases List.mem_append.mp (record_cover edge t u I sub.subset hy) with mem | mem
      · exact List.mem_append.mpr (.inl mem)
      · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨incl hy, decide_eq_true mem⟩))
    simpa only [List.length_append, len] using (sub.nodup hu).length_le_of_subset h

/-- Orthogonality on distinct indices, so loops are excluded by definition. -/
def orth (v : α → Vector9) (i j : α) : Bool :=
  decide (i ≠ j ∧ dot (v i) (v j) = 0)

omit [DecidableEq α] in
private theorem row_nonzero (v : α → Vector9) (i : α) (s : List α)
    (prod : (s.map (fun j => dot (v i) (v j) ^ 2)).prod ≠ 0) :
    ∀ j ∈ s, dot (v i) (v j) ≠ 0 := by
  induction s with
  | nil => simp
  | cons j s ih =>
    rw [List.map_cons, List.prod_cons] at prod
    rw [List.forall_mem_cons]
    refine ⟨fun eq => prod (by simp [eq]), ih (fun eq => prod (by rw [eq, Int.mul_zero]))⟩

theorem independent_of_incidence (v : α → Vector9) (a : List α)
    (nz : incidence v a ≠ 0) : Independent (orth v) a := by
  induction a with
  | nil => simp [Independent]
  | cons i a ih =>
    rw [incidence] at nz
    have row := row_nonzero v i a (fun eq => nz (by rw [eq, Int.zero_mul]))
    have tail := ih (fun eq => nz (by rw [eq, Int.mul_zero]))
    intro x hx y hy ne
    rcases List.mem_cons.mp hx with rfl | h
    · rcases List.mem_cons.mp hy with rfl | g
      · exact False.elim (ne rfl)
      · simp [orth, row y g]
    · rcases List.mem_cons.mp hy with rfl | g
      · have comm : dot (v x) (v y) = dot (v y) (v x) := by simp only [dot, Int.mul_comm]
        simp [orth, comm, row x h]
      · exact tail x h y g ne

/-- All forbidden independent supports in the rational point count are
covered by the actual events, including those witnessed in another order. -/
theorem covered {u : List α} (hu : u.Nodup) (v : α → Vector9) {m t d r : Nat}
    (degreeBound : MaxDegree (orth v) u t d) (budget : u.length < d * (r+1)) :
    Covered u m (independentSets u v m) (events (orth v) t ((m+44)/45) r u) := by
  classical
  apply covered_of_independent hu degreeBound budget
  intro I hI
  obtain ⟨layerMem, witness⟩ := List.mem_filter.mp hI
  obtain ⟨sub, len⟩ := mem_layer.mp layerMem
  obtain ⟨b, perm, nz⟩ := of_decide_eq_true witness
  exact ⟨sub, len, fun i hi j hj =>
    independent_of_incidence v b nz i (perm.subset hi) j (perm.subset hj)⟩

end PointCount.Records
