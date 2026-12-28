import Std

/-!
Finite counting and deterministic selection for the rational configuration proof.

A sample space is a list of configurations. Events are Boolean tests, and
`mass` counts incidences, with multiplicities. For the manuscript one can
list each m-subset once and take the record events and the labeled copies
as the two event families. The bounds on those families are hypotheses.
-/

namespace Selection

variable {α : Type}

/-- Sum over the events of the numbers of completions in each event. -/
def mass (events : List (α → Bool)) (xs : List α) : Nat :=
  (events.map (fun e => (xs.filter e).length)).sum

theorem mass_append (a b : List (α → Bool)) (xs : List α) :
    mass (a ++ b) xs = mass a xs + mass b xs := by
  simp [mass]

private theorem mass_cons (events : List (α → Bool)) (x : α) (xs : List α) :
    mass events (x :: xs) = (events.filter (fun e => e x)).length + mass events xs := by
  induction events with
  | nil => simp [mass]
  | cons p ps ih =>
    unfold mass at *
    cases e : p x <;> simp [List.filter_cons, e] at * <;> omega

/-- Union bound for an arbitrary list of events covering all rejected samples.
It permits extra events and overlap, including several labels for a copy. -/
theorem union_count_le (xs : List α) (events : List (α → Bool)) (bad : α → Bool)
    (cover : ∀ x ∈ xs, bad x = true → ∃ e ∈ events, e x = true) :
    (xs.filter bad).length ≤ mass events xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
    rw [mass_cons, List.filter_cons]
    split
    · rename_i hx
      have hit : 0 < (events.filter (fun e => e x)).length :=
        List.length_filter_pos_iff.mpr (cover x (by simp) hx)
      rw [List.length_cons]
      omega
    · omega

private theorem scale_loss {d a b n : Nat} (positive : 0 < n) (large : 2 < d)
    (ha : d * d * a ≤ n) (hb : d * d * b ≤ n) :
    d * (a + b) < n := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [← Nat.mul_assoc, Nat.mul_add]
  have h := Nat.mul_lt_mul_of_pos_right large positive
  rw [Nat.two_mul] at h
  exact Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) h

/-- Keeping the exponent symbolic avoids expanding large powers during proofs. -/
def pow10 (k : Nat) : Nat := 10^k

private theorem pow10_sq (k : Nat) : pow10 k * pow10 k = pow10 (k+k) :=
  (Nat.pow_add 10 k k).symm

private theorem pow10_large (k : Nat) (hk : 1 < k) : 2 < pow10 k :=
  Nat.lt_trans (by decide : 2 < 10^1) (Nat.pow_lt_pow_right (a := 10) (by decide) hk)

private theorem decimal_loss {a b n : Nat} (positive : 0 < n)
    (ha : pow10 2000 * a ≤ n) (hb : pow10 2000 * b ≤ n) :
    pow10 1000 * (a + b) < n := by
  have square : pow10 1000 * pow10 1000 = pow10 2000 := pow10_sq 1000
  exact scale_loss positive (pow10_large 1000 (by decide)) (by rw [square]; exact ha) (by rw [square]; exact hb)

private theorem retain {d hits n good : Nat}
    (hd : 1 ≤ d) (loss : d * hits < n) (all : n ≤ good + hits) :
    (d - 1) * n < d * good := by
  have bound := Nat.mul_le_mul_left d all
  rw [Nat.mul_add] at bound
  have large := Nat.mul_le_mul_right n hd
  rw [Nat.one_mul] at large
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- The sample fraction is strictly greater than 1 − 10^(-1000).
Each loss may equal 10^(-2000). All inequalities use integer counts. -/
theorem sample_count (xs : List α) (records copies : List (α → Bool)) (ok : α → Bool)
    (positive : 0 < xs.length)
    (cover : ∀ x ∈ xs, ok x = false → ∃ e ∈ records ++ copies, e x = true)
    (hrec : pow10 2000 * mass records xs ≤ xs.length)
    (hcopy : pow10 2000 * mass copies xs ≤ xs.length) :
    (pow10 1000 - 1) * xs.length < pow10 1000 * (xs.filter ok).length := by
  have bad := union_count_le xs (records ++ copies) (fun x => !ok x)
    (fun x hx h => cover x hx (by simpa using h))
  rw [mass_append] at bad
  have size := (List.filter_append_perm ok xs).length_eq
  rw [List.length_append] at size
  exact retain (Nat.zero_lt_of_lt (pow10_large 1000 (by decide)))
    (decimal_loss positive hrec hcopy) (size ▸ Nat.add_le_add_left bad (xs.filter ok).length)

/-- Transfer the bound to lists when every sample has the same positive
number of orderings. In the application this number is m factorial. -/
theorem ordered_count (xs : List α) (records copies : List (α → Bool)) (ok : α → Bool)
    (positive : 0 < xs.length)
    (cover : ∀ x ∈ xs, ok x = false → ∃ e ∈ records ++ copies, e x = true)
    (hrec : pow10 2000 * mass records xs ≤ xs.length)
    (hcopy : pow10 2000 * mass copies xs ≤ xs.length)
    (orders : Nat) (nonzero : 0 < orders) :
    (pow10 1000 - 1) * (orders * xs.length) <
      pow10 1000 * (orders * (xs.filter ok).length) ∧
    orders * (xs.filter ok).length ≤ orders * xs.length := by
  refine ⟨?_, Nat.mul_le_mul_left _ (List.length_filter_le _ _)⟩
  rw [Nat.mul_left_comm _ orders, Nat.mul_left_comm (pow10 1000) orders]
  exact Nat.mul_lt_mul_of_pos_left (sample_count xs records copies ok positive cover hrec hcopy)
    nonzero

/-- Special case when the two losses themselves are already bounded.
On ordered samples the tests can be the failure of the k-subset condition
and the presence of a complete bipartite configuration. -/
theorem two_losses (xs : List α) (badA badB : α → Bool) (positive : 0 < xs.length)
    (ha : pow10 2000 * (xs.filter badA).length ≤ xs.length)
    (hb : pow10 2000 * (xs.filter badB).length ≤ xs.length) :
    (pow10 1000 - 1) * xs.length <
      pow10 1000 * (xs.filter (fun x => !(badA x || badB x))).length := by
  have singleton (e : α → Bool) : mass [e] xs = (xs.filter e).length := by
    simp [mass]
  refine sample_count xs [badA] [badB] _ positive ?_ ?_ ?_
  · intro x _ h
    rw [Bool.not_eq_false', Bool.or_eq_true] at h
    rcases h with hA | hB
    · exact ⟨badA, by simp, hA⟩
    · exact ⟨badB, by simp, hB⟩
  · rw [singleton]
    exact ha
  · rw [singleton]
    exact hb

/-! ## Conditional expectations -/

private theorem split_mass (events : List (α → Bool)) (p : α → Bool) (xs : List α) :
    mass events (xs.filter (fun x => !p x)) + mass events (xs.filter p) = mass events xs := by
  induction events with
  | nil => simp [mass]
  | cons e es ih =>
    have he := ((List.filter_append_perm p xs).filter e).length_eq
    rw [List.filter_append, List.length_append] at he
    unfold mass at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Prefer exclusion when its conditional mean is at most that of inclusion.
A branch without completions is skipped whenever the other is feasible. -/
def branch (events : List (α → Bool)) (p : α → Bool) (xs : List α) : List α :=
  let no := xs.filter (fun x => !p x)
  let yes := xs.filter p
  if 0 < no.length ∧ mass events no * yes.length ≤ mass events yes * no.length
  then no else yes

/-- The conditional average number of event incidences never increases. -/
theorem branch_ratio (events : List (α → Bool)) (p : α → Bool) (xs : List α)
    (positive : 0 < xs.length) :
    0 < (branch events p xs).length ∧
    mass events (branch events p xs) * xs.length ≤
      mass events xs * (branch events p xs).length := by
  let no := xs.filter (fun x => !p x)
  let yes := xs.filter p
  have size : yes.length + no.length = xs.length := by
    simpa only [List.length_append] using (List.filter_append_perm p xs).length_eq
  have weight : mass events no + mass events yes = mass events xs := split_mass events p xs
  unfold branch
  dsimp only
  split
  · rename_i h
    refine ⟨h.1, ?_⟩
    change mass events no * xs.length ≤ mass events xs * no.length
    rw [← size, ← weight, Nat.mul_add, Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add_left h.2 _
  · rename_i h
    change ¬(0 < no.length ∧ mass events no * yes.length ≤ mass events yes * no.length) at h
    have nonempty : 0 < yes.length := by
      apply Nat.zero_lt_of_ne_zero
      intro eq
      exact h ⟨by omega, by rw [eq, Nat.mul_zero]; exact Nat.zero_le _⟩
    have smaller : mass events yes * no.length ≤ mass events no * yes.length := by
      by_cases hn : 0 < no.length
      · exact Nat.le_of_lt (Nat.not_le.mp (fun h' => h ⟨hn, h'⟩))
      · rw [show no.length = 0 by omega, Nat.mul_zero]
        exact Nat.zero_le _
    refine ⟨nonempty, ?_⟩
    change mass events yes * xs.length ≤ mass events xs * yes.length
    rw [← size, ← weight, Nat.mul_add, Nat.add_mul, Nat.add_comm]
    exact Nat.add_le_add_right smaller _

private theorem branch_small (events : List (α → Bool)) (p : α → Bool) (xs : List α)
    (small : mass events xs < xs.length) :
    mass events (branch events p xs) < (branch events p xs).length := by
  obtain ⟨pos, ratio⟩ := branch_ratio events p xs (Nat.zero_lt_of_lt small)
  have h := Nat.lt_of_le_of_lt ratio (Nat.mul_lt_mul_of_pos_right small pos)
  rw [Nat.mul_comm xs.length] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem branch_mem {events : List (α → Bool)} {p : α → Bool} {xs : List α}
    {x : α} (h : x ∈ branch events p xs) : x ∈ xs := by
  unfold branch at h
  dsimp only at h
  split at h <;> exact (List.mem_filter.mp h).1

private theorem branch_agree {events : List (α → Bool)} {p : α → Bool} {xs : List α}
    {x y : α} (hx : x ∈ branch events p xs) (hy : y ∈ branch events p xs) :
    p x = p y := by
  unfold branch at *
  dsimp only at hx hy
  split at hx
  · rename_i h
    rw [ite_eq_left h] at hy
    simp at hx hy
    exact hx.2.trans hy.2.symm
  · rename_i h
    rw [ite_eq_right h] at hy
    exact (List.mem_filter.mp hx).2.trans (List.mem_filter.mp hy).2.symm

/-- Binary decisions separate the configurations. For subsets one uses one
membership test for each vertex, in the desired decision order. -/
def Separates (tests : List (α → Bool)) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, (∀ t ∈ tests, t x = t y) → x = y

/-- Membership decisions in vertex order separate subsets represented
by their characteristic functions, including any fixed-size layer. -/
theorem membership_separates {n : Nat} (xs : List (Fin n → Bool)) :
    Separates ((List.finRange n).map (fun i x => x i)) xs := by
  intro x _ y _ agree
  funext i
  exact agree (fun z => z i)
    (List.mem_map_of_mem (f := fun j (z : Fin n → Bool) => z j) (List.mem_finRange i))

/-- At each decision retain the feasible branch of smaller conditional mean.
Choose the first remaining completion once all decisions are made. -/
def select (events : List (α → Bool)) : List (α → Bool) → List α → Option α
  | [], xs => xs.head?
  | t :: tests, xs => select events tests (branch events t xs)

/-- If the initial mean number of forbidden events is below one, the
deterministic selector returns a sample avoiding every event. -/
theorem select_avoids (events tests : List (α → Bool)) (xs : List α)
    (sep : Separates tests xs) (small : mass events xs < xs.length) :
    ∃ x ∈ xs, select events tests xs = some x ∧ ∀ e ∈ events, e x = false := by
  induction tests generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at small
    | cons x xs =>
      refine ⟨x, by simp, rfl, ?_⟩
      intro e he
      cases hx : e x with
      | false => rfl
      | true =>
        have bad := union_count_le (x :: xs) events (fun _ => true) (by
          intro y hy _
          have eq := sep y hy x (by simp) (by simp)
          exact ⟨e, he, eq ▸ hx⟩)
        rw [List.filter_eq_self.mpr (by simp)] at bad
        exact False.elim (Nat.not_le.mpr small bad)
  | cons t tests ih =>
    have tail : Separates tests (branch events t xs) := by
      intro x hx y hy agree
      apply sep x (branch_mem hx) y (branch_mem hy)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | mem
      · exact branch_agree hx hy
      · exact agree p mem
    obtain ⟨x, hx, result⟩ := ih _ tail (branch_small events t xs small)
    exact ⟨x, branch_mem hx, result⟩

/-- Applied to the two sums of event counts from the paper. The selector
uses the events and the decisions only, without evaluating the target
predicate on competing completions. -/
theorem select_valid (xs : List α) (records copies tests : List (α → Bool))
    (ok : α → Bool) (positive : 0 < xs.length) (sep : Separates tests xs)
    (cover : ∀ x ∈ xs, ok x = false → ∃ e ∈ records ++ copies, e x = true)
    (hrec : pow10 2000 * mass records xs ≤ xs.length)
    (hcopy : pow10 2000 * mass copies xs ≤ xs.length) :
    ∃ x ∈ xs, select (records ++ copies) tests xs = some x ∧ ok x = true := by
  have small : mass (records ++ copies) xs < xs.length := by
    rw [mass_append]
    have hd := Nat.zero_lt_of_lt (pow10_large 1000 (by decide))
    have bound := Nat.mul_le_mul_right (mass records xs + mass copies xs) hd
    rw [Nat.one_mul] at bound
    exact Nat.lt_of_le_of_lt bound (decimal_loss positive hrec hcopy)
  obtain ⟨x, hx, chosen, avoids⟩ := select_avoids _ _ _ sep small
  refine ⟨x, hx, chosen, ?_⟩
  cases h : ok x with
  | true => rfl
  | false =>
    obtain ⟨e, he, hit⟩ := cover x hx h
    rw [avoids e he] at hit
    exact Bool.noConfusion hit

end Selection
