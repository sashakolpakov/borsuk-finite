import Std

/-!
Boolean counting for a finite family of forbidden supports.

An assignment is a subset of a duplicate-free list of vertices, written in
the ambient order. A support is a list of vertices. Concatenation represents
union because evaluation tests containment, regardless of multiplicities.
The trace is computed in the point basis, with integer inclusion–exclusion.
This file does not identify a polynomial quotient with that point basis.
-/

namespace BooleanCount

variable {α : Type}

/-- Size-m subsets in the order induced by the ambient list. -/
def layer : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: u, m + 1 => layer u (m + 1) ++ (layer u m).map (x :: ·)

theorem mem_layer {s u : List α} {m : Nat} :
    s ∈ layer u m ↔ s.Sublist u ∧ s.length = m := by
  induction u generalizing s m with
  | nil => cases s <;> cases m <;> simp [layer]
  | cons x u ih =>
    cases m with
    | zero => cases s <;> simp [layer]
    | succ m =>
      rw [layer, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (h | ⟨r, hr, rfl⟩)
        · exact ⟨.inl h.1, h.2⟩
        · obtain ⟨h, len⟩ := ih.mp hr
          exact ⟨.inr ⟨r, rfl, h⟩, by simp [len]⟩
      · rintro ⟨h | ⟨r, rfl, h⟩, len⟩
        · exact .inl ⟨h, len⟩
        · exact .inr ⟨r, ih.mpr ⟨h, by simpa using len⟩, rfl⟩

private theorem nodup_cons_map {l : List (List α)} (x : α) (h : l.Nodup) :
    (l.map (x :: ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) h

theorem layer_nodup {u : List α} (hu : u.Nodup) (m : Nat) :
    (layer u m).Nodup := by
  induction u generalizing m with
  | nil => cases m <;> simp [layer]
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := List.nodup_cons.mp hu
    cases m with
    | zero => simp [layer]
    | succ m =>
      rw [layer]
      refine List.nodup_append.mpr ⟨ih hu _, nodup_cons_map x (ih hu _), ?_⟩
      intro a ha b hb eq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
      subst a
      exact hx ((mem_layer.mp ha).1.subset (by simp))

/-- Binomial coefficients by Pascal's recurrence, zero above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => choose n (m + 1) + choose n m

theorem layer_length (u : List α) (m : Nat) : (layer u m).length = choose u.length m := by
  induction u generalizing m with
  | nil => cases m <;> simp [layer, choose]
  | cons x u ih => cases m <;> simp [layer, choose, ih]

/-- Number of size-m subsets containing a fixed size-k subset of n vertices. -/
def coefficient (n m k : Nat) : Nat :=
  if k ≤ m then choose (n - k) (m - k) else 0

private theorem coefficient_succ (n m k : Nat) (hk : k ≤ n) :
    coefficient (n+1) (m+1) k = coefficient n (m+1) k + coefficient n m k := by
  unfold coefficient
  by_cases h : k ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h,
        show n + 1 - k = n - k + 1 by omega, show m + 1 - k = m - k + 1 by omega,
        choose]
  · by_cases h' : k = m+1
    · subst k
      simp [choose]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]

variable [DecidableEq α]

/-- The Boolean monomial indexed by a support. -/
def hit (a s : List α) : Bool := decide (a ⊆ s)

private theorem hit_skip {a : List α} {x : α} (hx : x ∉ a) (s : List α) :
    hit a (x :: s) = hit a s := by
  have h : a ⊆ x :: s ↔ a ⊆ s := by
    refine ⟨fun hs => ?_, List.subset_cons_of_subset x⟩
    intro y hy
    rcases List.mem_cons.mp (hs hy) with rfl | h
    · exact False.elim (hx hy)
    · exact h
  simp [hit, h]

theorem monomial_count {a u : List α} (ha : a.Sublist u) (hu : u.Nodup) (m : Nat) :
    (layer u m).countP (hit a) = coefficient u.length m a.length := by
  induction ha generalizing m with
  | slnil => cases m <;> simp [layer, coefficient, hit, choose]
  | @cons a u x hs ih =>
    obtain ⟨hx, hu⟩ := List.nodup_cons.mp hu
    have miss : x ∉ a := fun h => hx (hs.subset h)
    cases m with
    | zero => cases a <;> simp [layer, coefficient, hit, choose]
    | succ m =>
      have e : hit a ∘ (x :: ·) = hit a := funext (hit_skip miss)
      rw [layer, List.countP_append, List.countP_map, e, ih hu, ih hu, List.length_cons,
        coefficient_succ _ _ _ hs.length_le]
  | @cons_cons a u x hs ih =>
    obtain ⟨hx, hu⟩ := List.nodup_cons.mp hu
    have miss : x ∉ a := fun h => hx (hs.subset h)
    cases m with
    | zero => simp [layer, coefficient, hit]
    | succ m =>
      have h : (layer u (m+1)).countP (hit (x :: a)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hmem e
        exact hx ((mem_layer.mp hmem).1.subset
          (List.cons_subset.mp (of_decide_eq_true e)).1)
      have e : hit (x :: a) ∘ (x :: ·) = hit a := by
        funext s
        simp only [Function.comp_apply, hit, List.cons_subset, List.mem_cons,
          true_or, true_and, eq_self]
        exact hit_skip miss s
      rw [layer, List.countP_append, List.countP_map, h, e, ih hu]
      simp [coefficient]

/-- Canonicalize the union of any number of supports by filtering the universe. -/
def canonical (u a : List α) : List α :=
  u.filter (fun x => decide (x ∈ a))

theorem canonical_perm {u a : List α} (hu : u.Nodup)
    (ha : a.Nodup) (sub : a ⊆ u) : (canonical u a).Perm a := by
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hu) ha).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨sub h, h⟩⟩

private theorem canonical_eq {u a : List α} (hu : u.Nodup) (sub : a.Sublist u) :
    canonical u a = a := by
  have perm := canonical_perm hu (sub.nodup hu) sub.subset
  have step := sub.filter (fun x => decide (x ∈ a))
  have same : a.filter (fun x => decide (x ∈ a)) = a := by
    simp [List.filter_eq_self]
  rw [same] at step
  exact (step.eq_of_length perm.length_eq.symm).symm

/-- The trace of a monomial, including repeated labels or labels outside u. -/
def monoTrace (u : List α) (m : Nat) (a : List α) : Nat :=
  if a ⊆ u then coefficient u.length m (canonical u a).length else 0

theorem monoTrace_eq_count {u : List α} (hu : u.Nodup) (m : Nat) (a : List α) :
    monoTrace u m a = (layer u m).countP (hit a) := by
  unfold monoTrace
  split
  next h =>
    rw [← monomial_count (a := canonical u a) List.filter_sublist hu m]
    apply List.countP_congr
    intro s _
    simp only [hit, decide_eq_true_eq]
    constructor
    · intro hs x hx
      exact hs (List.mem_filter.mpr ⟨h hx, decide_eq_true hx⟩)
    · intro hs x hx
      exact hs (of_decide_eq_true (List.mem_filter.mp hx).2)
  next h =>
    symm
    apply List.countP_eq_zero.mpr
    intro s hs e
    exact h (List.Subset.trans (of_decide_eq_true e) (mem_layer.mp hs).1.subset)

/-- All forbidden monomials vanish. -/
def avoids (fs : List (List α)) (s : List α) : Bool :=
  fs.all (fun a => !hit a s)

/-- The value of a sum of squarefree monomials on a Boolean point. -/
def equation (fs : List (List α)) (s : List α) : Nat :=
  (fs.map (fun a => (hit a s).toNat)).sum

/-- Diagonal entry of the product of the factors 1 - z_F. -/
def mask (fs : List (List α)) (s : List α) : Nat :=
  (fs.map (fun a => 1 - (hit a s).toNat)).prod

theorem avoids_iff (fs : List (List α)) (s : List α) :
    avoids fs s = true ↔ ∀ a ∈ fs, ¬ a ⊆ s := by
  simp [avoids, List.all_eq_true, hit]

theorem equation_zero (fs : List (List α)) (s : List α) :
    equation fs s = 0 ↔ avoids fs s = true := by
  induction fs with
  | nil => simp [equation, avoids]
  | cons a fs ih =>
    cases h : hit a s <;> simp [equation, avoids, h] at ih ⊢
    exact ih

theorem mask_eq (fs : List (List α)) (s : List α) :
    mask fs s = (avoids fs s).toNat := by
  induction fs with
  | nil => simp [mask, avoids]
  | cons a fs ih =>
    cases h : hit a s <;> simp [mask, avoids, h] at ih ⊢
    exact ih

theorem mask_idempotent (fs : List (List α)) (s : List α) :
    mask fs s * mask fs s = mask fs s := by
  rw [mask_eq]
  cases avoids fs s <;> decide

theorem two_equations (fs gs : List (List α)) (s : List α) :
    mask (fs ++ gs) s = 1 ↔ equation fs s = 0 ∧ equation gs s = 0 := by
  rw [mask_eq, equation_zero, equation_zero]
  simp only [avoids, List.all_append]
  cases fs.all (fun a => !hit a s) <;> cases gs.all (fun a => !hit a s) <;> decide

/-- Signed expansion. The second term multiplies by z_F, adding F to the
current required support. The base case removes duplicate indices. -/
def traceIE (u : List α) (m : Nat) (a : List α) : List (List α) → Int
  | [] => monoTrace u m a
  | f :: fs => traceIE u m a fs - traceIE u m (a ++ f) fs

private theorem exclude_one (l : List (List α)) (a f : List α) (fs : List (List α)) :
    (l.countP (fun s => hit a s && avoids fs s) : Int) -
    (l.countP (fun s => hit (a ++ f) s && avoids fs s) : Int) =
    l.countP (fun s => hit a s && avoids (f :: fs) s) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have sum : hit (a ++ f) s = (hit a s && hit f s) := by
      simp [hit, List.append_subset]
    have test : avoids (f :: fs) s = (!hit f s && avoids fs s) := by
      simp [avoids]
    simp only [List.countP_cons, sum, test]
    cases hit a s <;> cases hit f s <;> cases avoids fs s <;> simp <;> omega

theorem traceIE_eq_count {u : List α} (hu : u.Nodup) (m : Nat) (a : List α)
    (fs : List (List α)) :
    traceIE u m a fs = ((layer u m).countP (fun s => hit a s && avoids fs s) : Int) := by
  induction fs generalizing a with
  | nil => simp [traceIE, monoTrace_eq_count hu, avoids]
  | cons f fs ih =>
    rw [traceIE, ih a, ih (a ++ f)]
    exact exclude_one _ _ _ _

def valid (u : List α) (m : Nat) (fs : List (List α)) : List (List α) :=
  (layer u m).filter (avoids fs)

theorem traceIE_correct {u : List α} (hu : u.Nodup) (m : Nat) (fs : List (List α)) :
    traceIE u m [] fs = ((valid u m fs).length : Int) := by
  simp [traceIE_eq_count hu, hit, List.countP_eq_length_filter, valid]

theorem trace_diagonal (u : List α) (m : Nat) (fs : List (List α)) :
    ((layer u m).map (mask fs)).sum = (valid u m fs).length := by
  unfold valid
  induction layer u m with
  | nil => simp
  | cons s l ih =>
    cases h : avoids fs s <;> simp [mask_eq, ih, h, Nat.add_comm]

theorem mem_valid {u s : List α} {m : Nat} {fs : List (List α)} :
    s ∈ valid u m fs ↔ s.Sublist u ∧ s.length = m ∧ avoids fs s = true := by
  simp [valid, mem_layer, and_assoc]

theorem valid_nodup {u : List α} (hu : u.Nodup) (m : Nat) (fs : List (List α)) :
    (valid u m fs).Nodup :=
  List.filter_sublist.nodup (layer_nodup hu m)

/-- Only the family of forbidden sets matters, including when a support is
listed more than once (e.g. interchanging the two sides of a biclique). -/
theorem valid_ext {fs gs : List (List α)}
    (h : ∀ s : List α, (∃ a ∈ fs, a ⊆ s) ↔ (∃ a ∈ gs, a ⊆ s))
    (u : List α) (m : Nat) : valid u m fs = valid u m gs := by
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  rw [avoids_iff, avoids_iff]
  simpa using not_congr (h s)

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fact k

/-- Enumerate orderings by choosing a first element and recursing. -/
def orders : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k+1, s => s.flatMap (fun x => (orders k (s.erase x)).map (x :: ·))

omit [DecidableEq α] in
private theorem length_blocks {β : Type} (l : List β) (f : β → List α)
    (size : Nat) (h : ∀ x ∈ l, (f x).length = size) :
    (l.flatMap f).length = l.length * size := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => size) h,
    List.map_const', List.sum_replicate_nat]

theorem orders_length {s : List α} {m : Nat} (hs : s.length = m) :
    (orders m s).length = fact m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [orders, fact, ← hs]
    apply length_blocks
    intro x hx
    rw [List.length_map]
    apply ih
    rw [List.length_erase_of_mem hx, hs, Nat.succ_sub_one]

theorem mem_orders {s t : List α} {m : Nat} (hs : s.length = m) :
    t ∈ orders m s ↔ s.Perm t := by
  induction m generalizing s t with
  | zero =>
    have e : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    simp [orders]
  | succ m ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, ht⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      have he : (s.erase x).length = m := by
        rw [List.length_erase_of_mem hx, hs, Nat.succ_sub_one]
      exact (List.perm_cons_erase hx).trans (.cons x ((ih he).mp hr))
    · intro h
      cases t with
      | nil => simp [h.eq_nil] at hs
      | cons x r =>
        have hx : x ∈ s := h.mem_iff.mpr (by simp)
        have he : (s.erase x).length = m := by
          rw [List.length_erase_of_mem hx, hs, Nat.succ_sub_one]
        have h' : (s.erase x).Perm r := ((List.perm_cons_erase hx).symm.trans h).cons_inv
        exact ⟨x, hx, List.mem_map.mpr ⟨r, (ih he).mpr h', rfl⟩⟩

theorem orders_nodup {s : List α} (hs : s.Nodup) (m : Nat) :
    (orders m s).Nodup := by
  induction m generalizing s with
  | zero => simp [orders]
  | succ m ih =>
    rw [orders]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      exact nodup_cons_map x (ih (List.erase_sublist.nodup hs))
    · apply List.Pairwise.imp_of_mem _ hs
      intro a b _ _ ne t ht v hv e
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj e).1

/-- All ordered lists corresponding to valid subsets. -/
def ordered (u : List α) (m : Nat) (fs : List (List α)) : List (List α) :=
  (valid u m fs).flatMap (orders m)

private theorem avoids_perm (fs : List (List α)) {s t : List α} (h : s.Perm t) :
    avoids fs s = true ↔ avoids fs t = true := by
  rw [avoids_iff, avoids_iff]
  exact ⟨fun hx f hf hsub => hx f hf (hsub.trans h.symm.subset),
    fun hx f hf hsub => hx f hf (hsub.trans h.subset)⟩

/-- Membership is exactly distinctness, size, containment in the input
and vanishing of both nonnegative sums. -/
theorem mem_ordered {u t : List α} (hu : u.Nodup) {m : Nat} {fs gs : List (List α)} :
    t ∈ ordered u m (fs ++ gs) ↔
      t.Nodup ∧ t.length = m ∧ t ⊆ u ∧ equation fs t = 0 ∧ equation gs t = 0 := by
  rw [ordered, List.mem_flatMap, equation_zero, equation_zero]
  have test : avoids (fs ++ gs) t = true ↔ avoids fs t = true ∧ avoids gs t = true := by
    simp [avoids]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨sub, len, ok⟩ := mem_valid.mp hs
    have p := (mem_orders len).mp ht
    exact ⟨p.nodup (sub.nodup hu), p.length_eq.symm.trans len,
      p.symm.subset.trans sub.subset, test.mp ((avoids_perm _ p).mp ok)⟩
  · rintro ⟨nd, len, sub, ok⟩
    have p := canonical_perm hu nd sub
    have size := p.length_eq.trans len
    exact ⟨canonical u t, mem_valid.mpr
      ⟨List.filter_sublist, size, (avoids_perm _ p).mpr (test.mpr ok)⟩,
      (mem_orders size).mpr p⟩

theorem ordered_nodup {u : List α} (hu : u.Nodup) (m : Nat) (fs : List (List α)) :
    (ordered u m fs).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro s hs
    exact orders_nodup ((mem_valid.mp hs).1.nodup hu) m
  · apply List.Pairwise.imp_of_mem _ (valid_nodup hu m fs)
    intro a b ha hb ne t ht v hv e
    subst v
    obtain ⟨asub, alen, _⟩ := mem_valid.mp ha
    obtain ⟨bsub, blen, _⟩ := mem_valid.mp hb
    have p := ((mem_orders alen).mp ht).trans ((mem_orders blen).mp hv).symm
    apply ne
    rw [← canonical_eq hu asub, ← canonical_eq hu bsub]
    apply List.filter_congr
    intro x _
    simp only [p.mem_iff]

theorem fact_pos (m : Nat) : 0 < fact m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

/-- Each valid subset contributes exactly m! orderings. -/
theorem ordered_length (u : List α) (m : Nat) (fs : List (List α)) :
    (ordered u m fs).length = fact m * (valid u m fs).length := by
  have each : ∀ s ∈ valid u m fs, (orders m s).length = fact m :=
    fun _ h => orders_length (mem_valid.mp h).2.1
  rw [ordered, length_blocks _ _ _ each, Nat.mul_comm]

/-- The ordered count is m! times the integer trace of inclusion–exclusion. -/
theorem ordered_count {u : List α} (hu : u.Nodup) (m : Nat) (fs gs : List (List α)) :
    ((ordered u m (fs ++ gs)).length : Int) =
      (fact m : Int) * traceIE u m [] (fs ++ gs) := by
  rw [traceIE_correct hu, ordered_length]
  simp

end BooleanCount
