import PointCount.WeightedBounds

/-!
The finite part of the weighted perpendicularity argument. A score draw
is represented by its comparison pattern on the finite list of lines,
with the null event of tied scores on edges removed. Only the probability
bounds for these comparisons and the basis extension properties are inputs.
-/

namespace PointCount.Weighted
open Lean.Grind Std
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {α β : Type}

def total (u : List α) (f : α → K) : K := (u.map f).sum

private theorem cons (i : α) (u : List α) (f : α → K) :
    total (i :: u) f = f i + total u f := by rw [total, List.map_cons, List.sum_cons]; rfl

private theorem add (u : List α) (f g : α → K) :
    total u (fun i => f i + g i) = total u f + total u g := by
  induction u with
  | nil => simp only [total, List.map_nil, List.sum_nil]; grind
  | cons i u ih => rw [cons, cons, cons, ih]; grind

private theorem mul (u : List α) (a : K) (f : α → K) :
    total u (fun i => a * f i) = a * total u f := by
  induction u with
  | nil => simp only [total, List.map_nil, List.sum_nil]; grind
  | cons i u ih => rw [cons, cons, ih]; grind

private theorem scale (u : List α) (a : K) (f : α → K) :
    total u (fun i => f i * a) = total u f * a := by
  induction u with
  | nil => simp only [total, List.map_nil, List.sum_nil]; grind
  | cons i u ih => rw [cons, cons, ih]; grind

private theorem zero {u : List α} {f : α → K} (h : ∀ i ∈ u, f i = 0) :
    total u f = 0 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [cons, h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem i hj))]
    grind

private theorem swap (u : List α) (v : List β) (f : α → β → K) :
    total u (fun i => total v (f i)) = total v (fun j => total u (fun i => f i j)) := by
  induction u with
  | nil => exact (zero (fun _ _ => rfl)).symm
  | cons i u ih =>
    simp only [cons, ih, add]

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

omit [LawfulOrderLT K] in
private theorem mono {u : List α} {f g : α → K} (h : ∀ i ∈ u, f i ≤ g i) :
    total u f ≤ total u g := by
  induction u with
  | nil => exact le_refl _
  | cons i u ih =>
    rw [cons, cons]
    exact OrderedAdd.add_le_add (h i (by simp)) (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

omit [LawfulOrderLT K] in
private theorem nonneg {u : List α} {f : α → K} (h : ∀ i ∈ u, 0 ≤ f i) :
    0 ≤ total u f := by
  have z : total u (fun _ => (0 : K)) = 0 := zero (fun _ _ => rfl)
  exact z ▸ (mono (u := u) (f := fun _ => 0) h)

private theorem term {u : List α} {f : α → K} (h : ∀ i ∈ u, 0 ≤ f i) {j : α} (hj : j ∈ u) :
    f j ≤ total u f := by
  induction u with
  | nil => simp at hj
  | cons i u ih =>
    have hp := h i (by simp)
    have tail := fun k hk => h k (List.mem_cons_of_mem i hk)
    rw [cons]
    rcases List.mem_cons.mp hj with eq | mem
    · have := nonneg tail
      rw [eq]
      grind
    · have := ih tail mem
      grind

/-- Total weight on a subset of the listed indices. -/
def mass (u : List α) (w : α → K) (p : α → Prop) : K :=
  total u (fun i => if p i then w i else 0)

private theorem unique_mass {u : List α} (nd : u.Nodup) (p : α → Prop)
    (one : ∀ i ∈ u, ∀ j ∈ u, p i → p j → i = j) :
    mass u (fun _ => (1 : K)) p ≤ 1 := by
  unfold mass
  induction u with
  | nil => change (0 : K) ≤ 1; grind
  | cons i u ih =>
    rw [cons]
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases h : p i
    · rw [ite_eq_left h, zero, Semiring.add_zero]
      · exact le_refl _
      intro j hj
      rw [ite_eq_right]
      intro hjp
      have := one i (by simp) j (List.mem_cons_of_mem i hj) h hjp
      exact out (this.symm ▸ hj)
    · rw [ite_eq_right h, AddCommMonoid.zero_add]
      exact ih tail (fun j hj k hk => one j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))

/-- A successful prefix is stored in reverse order. In the geometric use
it is an independent list in the hyperplane perpendicular to i. -/
structure BasisDraws (u : List α) (w h : α → K) (valid : α → List α → Prop) : Prop where
  start : ∀ i ∈ u, valid i []
  step : ∀ s : List α, s ⊆ u → s.length < 8 → ∀ i ∈ u, valid i s →
    h i ≤ mass u w (fun j => valid i (j :: s))
  disjoint : ∀ s : List α, s ⊆ u → s.length = 8 → ∀ i ∈ u, ∀ j ∈ u,
    valid i s → valid j s → i = j

variable {u : List α} {w h : α → K} {valid : α → List α → Prop}

private theorem nonneg_pow {a : K} (ha : 0 ≤ a) (b : Nat) : 0 ≤ a^b := by
  induction b with
  | zero => rw [Semiring.pow_zero]; grind
  | succ b ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih ha

/-- Sum the lower bounds on completion probabilities by backward induction.
A completed basis determines at most one perpendicular line. -/
theorem basis_bound (nd : u.Nodup) (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (hn : ∀ i ∈ u, 0 ≤ h i) (basis : BasisDraws u w h valid) :
    total u (fun i => (h i)^8) ≤ 1 := by
  have complete (k : Nat) (s : List α) (sub : s ⊆ u) (len : s.length + k = 8) :
      total u (fun i => if valid i s then (h i)^k else 0) ≤ 1 := by
    induction k generalizing s with
    | zero =>
      simp only [Semiring.pow_zero]
      exact unique_mass nd (fun i => valid i s) (basis.disjoint s sub len)
    | succ k ih =>
      let f := fun i j => w j * (if valid i (j :: s) then (h i)^k else 0)
      have row (i : α) (hi : i ∈ u) :
          (if valid i s then (h i)^(k+1) else 0) ≤ total u (f i) := by
        by_cases ok : valid i s
        · rw [ite_eq_left ok, Semiring.pow_succ]
          have lb := basis.step s sub (by omega) i hi ok
          apply le_trans (OrderedRing.mul_le_mul_of_nonneg_left lb (nonneg_pow (hn i hi) k))
          rw [mass, ← mul]
          apply mono
          intro j hj
          unfold f
          split <;> grind
        · rw [ite_eq_right ok]
          apply nonneg
          intro j hj
          apply OrderedRing.mul_nonneg (wn j hj)
          split
          · exact nonneg_pow (hn i hi) k
          · exact le_refl _
      apply le_trans (mono row)
      rw [swap]
      apply le_trans _ (le_of_eq unit)
      apply mono
      intro j hj
      have hstep := ih (j :: s) (List.cons_subset.mpr ⟨hj,sub⟩) (by simp; omega)
      unfold f
      rw [mul]
      simpa only [Semiring.mul_one] using OrderedRing.mul_le_mul_of_nonneg_left hstep (wn j hj)
  apply le_trans _ (complete 8 [] (by simp) rfl)
  apply mono
  intro i hi
  rw [ite_eq_left (basis.start i hi)]
  exact le_refl _

/-- A score draw is encoded by the line scores x and squared lengths p
of the projections onto the chosen seven-dimensional subspaces. -/
structure Draw (α K : Type) where
  x : α → K
  p : α → K

variable {edge inside : α → α → Prop} {t : K}

def pass (t : K) (g : Draw α K) (i : α) : Prop := t < g.x i

def good (t : K) (g : Draw α K) (i : α) : Prop :=
  pass t g i ∧ g.p i ≤ g.x i

/-- In a weight tie the line of lower score is deleted. -/
def lighter (w : α → K) (g : Draw α K) (i j : α) : Prop :=
  w i < w j ∨ (w i = w j ∧ g.x i < g.x j)

def kill (edge : α → α → Prop) (w : α → K) (t : K) (g : Draw α K) (i j : α) : Prop :=
  edge i j ∧ good t g i ∧ good t g j ∧ lighter w g i j

def keep (u : List α) (edge : α → α → Prop) (w : α → K) (t : K)
    (g : Draw α K) (i : α) : Prop :=
  good t g i ∧ ¬ ∃ j ∈ u, kill edge w t g i j

def outside (edge inside : α → α → Prop) (i j : α) : Prop :=
  edge i j ∧ ¬inside i j

def wins (t : K) (g : Draw α K) (i j : α) : Prop :=
  pass t g i ∧ pass t g j ∧ g.x i < g.x j

/-- The payment is charged to the lower score, irrespective of which
line has the lower weight. Only outside neighbors contribute. -/
def charge (edge inside : α → α → Prop) (w : α → K) (t : K)
    (g : Draw α K) (i j : α) : K :=
  if outside edge inside i j ∧ wins t g i j then w j else 0

def loss (edge : α → α → Prop) (w : α → K) (t : K) (g : Draw α K) (i j : α) : K :=
  if kill edge w t g i j then w i else 0

structure Admissible (u : List α) (edge inside : α → α → Prop) (g : Draw α K) : Prop where
  strict : ∀ i ∈ u, ∀ j ∈ u, edge i j → g.x i ≠ g.x j
  projection : ∀ i ∈ u, ∀ j ∈ u, inside i j → g.x j ≤ g.p i

def Free (edge : α → α → Prop) (s : List α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬edge i j

def survivors (u : List α) (edge : α → α → Prop) (w : α → K) (t : K)
    (g : Draw α K) : List α := u.filter fun i => decide (keep u edge w t g i)

theorem survivors_free (sym : ∀ i j, edge i j → edge j i)
    {g : Draw α K} (ok : Admissible u edge inside g) :
    Free edge (survivors u edge w t g) := by
  intro i hi j hj e
  have mem (x) (h : x ∈ survivors u edge w t g) : x ∈ u ∧ keep u edge w t g x :=
    ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  have hi := mem i hi
  have hj := mem j hj
  have neq := ok.strict i hi.1 j hj.1 e
  by_cases h : lighter w g i j
  · exact hi.2.2 ⟨j,hj.1,e,hi.2.1,hj.2.1,h⟩
  · have rev : lighter w g j i := by unfold lighter at *; grind
    exact hj.2.2 ⟨i,hi.1,sym i j e,hj.2.1,hi.2.1,rev⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem mass_filter (u : List α) (w : α → K) (p : α → Prop) :
    total (u.filter fun i => decide (p i)) w = mass u w p := by
  unfold mass
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.filter_cons, cons]
    simp only [decide_eq_true_eq]
    split
    · rw [cons, ih]
    · rw [ih, AddCommMonoid.zero_add]

private theorem charge_side (wn : ∀ i ∈ u, 0 ≤ w i)
    {g : Draw α K} (ok : Admissible u edge inside g)
    (i : α) (hi : i ∈ u) (j : α) (hj : j ∈ u)
    (e : edge i j) (gi : good t g i) (gj : good t g j) (lt : g.x i < g.x j) :
    loss edge w t g i j + loss edge w t g j i ≤
      charge edge inside w t g i j + charge edge inside w t g j i := by
  have out : ¬inside i j := by
    intro inn
    have := ok.projection i hi j hj inn
    have := gi.2
    grind
  have paid : outside edge inside i j ∧ wins t g i j := ⟨⟨e,out⟩,gi.1,gj.1,lt⟩
  have none : ¬(outside edge inside j i ∧ wins t g j i) := fun h => (not_lt.mpr (le_of_lt lt)) h.2.2.2
  unfold charge loss
  rw [ite_eq_left paid, ite_eq_right none]
  have := wn j hj
  unfold kill lighter
  split <;> split <;> grind

private theorem charge_pair (wn : ∀ i ∈ u, 0 ≤ w i)
    (sym : ∀ i j, edge i j → edge j i) {g : Draw α K} (ok : Admissible u edge inside g)
    (i : α) (hi : i ∈ u) (j : α) (hj : j ∈ u) :
    loss edge w t g i j + loss edge w t g j i ≤
      charge edge inside w t g i j + charge edge inside w t g j i := by
  by_cases active : edge i j ∧ good t g i ∧ good t g j
  · obtain ⟨e,gi,gj⟩ := active
    have diff := ok.strict i hi j hj e
    by_cases lt : g.x i < g.x j
    · exact charge_side wn ok i hi j hj e gi gj lt
    · rw [AddCommMonoid.add_comm, AddCommMonoid.add_comm (charge _ _ _ _ _ _ _)]
      exact charge_side wn ok j hj i hi (sym i j e) gj gi (by grind)
  · have no : ¬kill edge w t g i j := fun h => active ⟨h.1,h.2.1,h.2.2.1⟩
    have nor : ¬kill edge w t g j i := fun h => active ⟨sym j i h.1,h.2.2.1,h.2.1⟩
    unfold loss charge
    rw [ite_eq_right no, ite_eq_right nor]
    have := wn i hi
    have := wn j hj
    split <;> split <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem both (u : List α) (f : α → α → K) :
    total u (fun i => total u (fun j => f i j + f j i)) =
      total u (fun i => total u (f i)) + total u (fun i => total u (f i)) := by
  simp only [add]
  rw [← swap u u f]

/-- For each draw the cost of deleting endpoints is at most the sum
of charges to the ordered outside-neighbor pairs. -/
theorem survivor_cost (wn : ∀ i ∈ u, 0 ≤ w i)
    (sym : ∀ i j, edge i j → edge j i) {g : Draw α K} (ok : Admissible u edge inside g) :
    mass u w (good t g) ≤ total (survivors u edge w t g) w +
      total u (fun i => total u (charge edge inside w t g i)) := by
  have twice := mono (u := u) (fun i hi => mono (u := u) (charge_pair (t := t) wn sym ok i hi))
  rw [both, both] at twice
  have compare : total u (fun i => total u (loss edge w t g i)) ≤
      total u (fun i => total u (charge edge inside w t g i)) := by grind
  apply le_trans _ (OrderedAdd.add_le_add (le_refl _) compare)
  rw [survivors, mass_filter, mass, mass, ← add]
  apply mono
  intro i hi
  have wi := wn i hi
  have nn (j : α) (_ : j ∈ u) : 0 ≤ loss edge w t g i j := by
    unfold loss
    split <;> grind
  by_cases dropped : ∃ j ∈ u, kill edge w t g i j
  · obtain ⟨j,hj,h⟩ := dropped
    have pay := term nn hj
    rw [show loss edge w t g i j = w i from ite_eq_left h] at pay
    split <;> split <;> grind
  · have := nonneg nn
    unfold keep
    split <;> split <;> grind

/-- The continuous probability calculation is used only through this
finite distribution of comparison patterns. At threshold 3999/8000, A
bounds the cap probability from below, C bounds the projection rejection
probability, and B/2 bounds the oriented two-cap probability. -/
structure Experiment (u : List α) (edge inside : α → α → Prop)
    (atoms : List (Draw α K)) (π : Draw α K → K) (t A B C : K) : Prop where
  nonnegative : ∀ g ∈ atoms, 0 ≤ π g
  normalized : total atoms π = 1
  admissible : ∀ g ∈ atoms, Admissible u edge inside g
  cap : ∀ i ∈ u, A ≤ mass atoms π (fun g => pass t g i)
  reject : ∀ i ∈ u, mass atoms π (fun g => pass t g i ∧ g.x i < g.p i) ≤ C
  both : ∀ i ∈ u, ∀ j ∈ u, edge i j → mass atoms π (fun g => wins t g i j) ≤ B / 2

variable {atoms : List (Draw α K)} {π : Draw α K → K} {A B C : K}

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem fubini (u : List α) (v : List β) (p : β → K) (f : β → α → K) :
    total v (fun b => p b * total u (f b)) =
    total u (fun i => total v (fun b => p b * f b i)) := by
  simp only [← mul]
  rw [swap]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem integral (v : List β) (π : β → K) (p : β → Prop) (b : K) :
    total v (fun g => π g * if p g then b else 0) = mass v π p * b := by
  unfold mass
  rw [← scale]
  have eq (g : β) : π g * (if p g then b else 0) = (if p g then π g else 0) * b := by
    split <;> grind
  simp only [eq]

private theorem good_weight (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (law : Experiment u edge inside atoms π t A B C) :
    A - C ≤ total atoms (fun g => π g * mass u w (good t g)) := by
  have single (i : α) (hi : i ∈ u) :
      A - C ≤ mass atoms π (fun g => good t g i) := by
    have cover : mass atoms π (fun g => pass t g i) ≤
        mass atoms π (fun g => good t g i) +
        mass atoms π (fun g => pass t g i ∧ g.x i < g.p i) := by
      rw [mass, mass, mass, ← add]
      apply mono
      intro g hg
      unfold good
      split <;> split <;> split <;> grind
    have hp := law.cap i hi
    have hr := law.reject i hi
    grind
  unfold mass
  rw [fubini]
  have low : total u (fun i => (A-C) * w i) = A-C := by rw [mul, unit, Semiring.mul_one]
  apply le_trans (le_of_eq low.symm)
  apply mono
  intro i hi
  rw [integral]
  exact OrderedRing.mul_le_mul_of_nonneg_right (single i hi) (wn i hi)

private theorem expected_charge (wn : ∀ i ∈ u, 0 ≤ w i)
    (outside_mass : ∀ i ∈ u, h i = mass u w (outside edge inside i))
    (law : Experiment u edge inside atoms π t A B C) :
    total atoms (fun g => π g * total u (fun i => total u (charge edge inside w t g i))) ≤
      B / 2 * total u h := by
  rw [fubini, ← mul]
  apply mono
  intro i hi
  rw [outside_mass i hi, mass, ← mul, fubini]
  apply mono
  intro j hj
  unfold charge
  by_cases e : outside edge inside i j
  · simp only [e, true_and, ite_eq_left]
    rw [integral]
    exact OrderedRing.mul_le_mul_of_nonneg_right (law.both i hi j hj e.1) (wn j hj)
  · simp only [e, false_and, ite_false, Semiring.mul_zero]
    exact le_of_eq (zero fun _ _ => rfl)

theorem expected_weight (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (sym : ∀ i j, edge i j → edge j i)
    (outside_mass : ∀ i ∈ u, h i = mass u w (outside edge inside i))
    (law : Experiment u edge inside atoms π t A B C) :
    A - C - B / 2 * total u h ≤
      total atoms (fun g => π g * total (survivors u edge w t g) w) := by
  have pointwise (g : Draw α K) (hg : g ∈ atoms) :
      π g * mass u w (good t g) ≤ π g * total (survivors u edge w t g) w +
        π g * total u (fun i => total u (charge edge inside w t g i)) := by
    rw [← Semiring.left_distrib]
    exact OrderedRing.mul_le_mul_of_nonneg_left (survivor_cost wn sym (law.admissible g hg))
      (law.nonnegative g hg)
  have low := le_trans (good_weight wn unit law) (mono pointwise)
  rw [add] at low
  have cap := expected_charge wn outside_mass law
  grind

/-- Whenever the lower bound exceeds the target, a particular draw
produces a sublist of the required weight. -/
theorem survivor_exists (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (sym : ∀ i j, edge i j → edge j i)
    (outside_mass : ∀ i ∈ u, h i = mass u w (outside edge inside i))
    (law : Experiment u edge inside atoms π t A B C)
    {target : K} (high : target < A - C - B / 2 * total u h) :
    ∃ s : List α, s.Sublist u ∧ Free edge s ∧ target < total s w := by
  apply Classical.byContradiction
  intro fail
  have small (g : Draw α K) (hg : g ∈ atoms) :
      π g * total (survivors u edge w t g) w ≤ π g * target := by
    apply OrderedRing.mul_le_mul_of_nonneg_left _ (law.nonnegative g hg)
    apply not_lt.mp
    intro big
    exact fail ⟨_,List.filter_sublist,survivors_free sym (law.admissible g hg),big⟩
  have low := le_trans (expected_weight wn unit sym outside_mass law) (mono small)
  rw [scale, law.normalized, Semiring.one_mul] at low
  exact (not_lt.mpr low) high

/-- The finite independent-set conclusion with the paper's numerical bounds. -/
theorem independent (nd : u.Nodup) (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (sym : ∀ i j, edge i j → edge j i)
    (outside_mass : ∀ i ∈ u, h i = mass u w (outside edge inside i))
    (basis : BasisDraws u w h valid) (law : Experiment u edge inside atoms π t A B C)
    (ha : 222280834 / 10^10 < A) (hb : B < 8741 / 10^21) (hc : C < 735 / 10^9)
    (n : u.length ≤ 62000000000000) :
    ∃ s : List α, s.Sublist u ∧ Free edge s ∧ 1 / 45 < total s w := by
  have hn (i : α) (hi : i ∈ u) : 0 ≤ h i := by
    rw [outside_mass i hi, mass]
    apply nonneg
    intro j hj
    split
    · exact wn j hj
    · exact le_refl _
  have hs := basis_bound nd wn unit hn basis
  exact survivor_exists wn unit sym outside_mass law (WeightedBounds.estimate n hn hs ha hb hc)

/-- A fortiori this applies when every independent set weighs strictly
less than 1/45. Equality at the threshold is also allowed here. -/
theorem size (nd : u.Nodup) (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (sym : ∀ i j, edge i j → edge j i)
    (outside_mass : ∀ i ∈ u, h i = mass u w (outside edge inside i))
    (basis : BasisDraws u w h valid) (law : Experiment u edge inside atoms π t A B C)
    (ha : 222280834 / 10^10 < A) (hb : B < 8741 / 10^21) (hc : C < 735 / 10^9)
    (small : ∀ s : List α, s.Sublist u → Free edge s → total s w ≤ 1 / 45) :
    62000000000000 < u.length := by
  apply Nat.lt_of_not_ge
  intro n
  obtain ⟨s,sub,free,big⟩ := independent nd wn unit sym outside_mass basis law ha hb hc n
  exact (not_lt.mpr (small s sub free)) big

/-- For each i, flat i describes the candidate subspaces of dimension
seven in its perpendicular hyperplane. Every shorter successful prefix
fits inside a candidate, and any perpendicular line outside that candidate
extends the prefix. The chosen flat has maximal perpendicular weight. -/
structure FlatData (u : List α) (w : α → K) (edge inside : α → α → Prop)
    (valid : α → List α → Prop) (flat : α → (α → Prop) → Prop) : Prop where
  start : ∀ i ∈ u, valid i []
  extend : ∀ s : List α, s ⊆ u → s.length < 8 → ∀ i ∈ u, valid i s →
    ∃ f : α → Prop, flat i f ∧ ∀ j ∈ u, edge i j → ¬f j → valid i (j :: s)
  maximum : ∀ i ∈ u, ∀ f, flat i f →
    mass u w (fun j => edge i j ∧ f j) ≤ mass u w (fun j => edge i j ∧ inside i j)
  unique : ∀ s : List α, s ⊆ u → s.length = 8 → ∀ i ∈ u, ∀ j ∈ u,
    valid i s → valid j s → i = j

variable {flat : α → (α → Prop) → Prop}

theorem FlatData.draws (geom : FlatData u w edge inside valid flat)
    (wn : ∀ i ∈ u, 0 ≤ w i) :
    BasisDraws u w (fun i => mass u w (outside edge inside i)) valid := by
  refine ⟨geom.start, ?_, geom.unique⟩
  intro s sub len i hi ok
  obtain ⟨f,hf,ext⟩ := geom.extend s sub len i hi ok
  have max := geom.maximum i hi f hf
  have cover : mass u w (outside edge inside i) + mass u w (fun j => edge i j ∧ inside i j) ≤
      mass u w (fun j => valid i (j :: s)) + mass u w (fun j => edge i j ∧ f j) := by
    unfold mass outside
    rw [← add, ← add]
    apply mono
    intro j hj
    have wj := wn j hj
    have extj := ext j hj
    grind
  grind

/-- The finite reduction for Section 10. The spherical law enters via
the finite comparison events of the experiment and the three squared
estimates. The geometric hypotheses are the flat and basis properties. -/
theorem size_squared (nd : u.Nodup) (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (sym : ∀ i j, edge i j → edge j i)
    (geom : FlatData u w edge inside valid flat)
    (law : Experiment u edge inside atoms π WeightedBounds.t A B C)
    {pi : K} (hpi : 31415 / 10000 ≤ pi) (bounds : WeightedBounds.Squared A B C pi)
    (small : ∀ s : List α, s.Sublist u → Free edge s → total s w < 1 / 45) :
    62000000000000 < u.length := by
  obtain ⟨ha,hb,hc⟩ := WeightedBounds.numeric hpi bounds
  exact size nd wn unit sym (fun _ _ => rfl) (geom.draws wn) law ha hb hc
    (fun s sub free => le_of_lt (small s sub free))

end
end PointCount.Weighted
