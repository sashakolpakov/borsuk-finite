import PointCount.Rational

/-!
A decimal coding bound for integral orthogonality configurations.

The target is the support list in PointCount.Rational. An elementary packing
argument gives the required upper bound on its length at every height 10^n
with n < 10^7. The asymptotic in the paper is a separate result.

For each side take the integral double annihilator of its representatives.
Find generators in order of increasing decimal scale. If e records a threshold
of 10^(e+1), the choice of this generator costs at most 10^(18 + 9e). Within
the chosen span the same generator contributes only 10^(n+1-e) to the number
of possible points. Ten points on that side more than pay for the generator.
The two sides together have at most nine generators.
-/

namespace PointCount.Bipartite

open Configuration BooleanCount
abbrev V := Configuration.Vector9

def lin (a : Int) (x : V) (b : Int) (y : V) : V := fun i => a * x i + b * y i

/-- A closure defined by integral linear tests. No change of fields is needed. -/
def Span (s : List V) (x : V) : Prop :=
  ∀ z : V, (∀ y ∈ s, dot y z = 0) → dot x z = 0

def Orth (s t : List V) : Prop := ∀ x ∈ s, ∀ y ∈ t, dot x y = 0

/-- Each entry has a witness annihilating all later entries but not itself. -/
def Tri : List V → Prop
  | [] => True
  | x :: s => ¬Span s x ∧ Tri s

theorem symm (x y : V) : dot x y = dot y x := by simp only [dot, Int.mul_comm]

theorem linear (a : Int) (x : V) (b : Int) (y z : V) :
    dot (lin a x b y) z = a * dot x z + b * dot y z := by
  unfold dot lin
  induction List.finRange 9 with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

variable {s t : List V} {x y : V}

theorem zero_dot (x : V) : dot (fun _ => 0) x = 0 := by
  unfold dot
  induction List.finRange 9 <;> simp_all

theorem span_mem (h : x ∈ s) : Span s x := fun _ f => f _ h

theorem Span.trans (hx : Span s x) (h : ∀ y ∈ s, Span t y) : Span t x :=
  fun z f => hx z (fun y hy => h y hy z f)

theorem Span.mono (hx : Span s x) (h : s ⊆ t) : Span t x :=
  hx.trans (fun _ hy => span_mem (h hy))

theorem together (a b : Int) (hx : Span s x) (hy : Span s y) : Span s (lin a x b y) := by
  intro z hz
  rw [linear, hx z hz, hy z hz]
  simp

theorem orth_span (h : Orth s t) (hx : Span s x) (hy : Span t y) : dot x y = 0 :=
  hx y (fun u hu => by
    rw [symm]
    exact hy u (fun v hv => (symm v u).trans (h u hu v hv)))

theorem eq_of_orth (hx : Span s x) (hy : Span s y)
    (h : ∀ z ∈ s, dot x z = dot y z) : x = y := by
  let d := lin 1 x (-1) y
  have hd : Span s d := together _ _ hx hy
  have hz : dot d d = 0 := hd d (by
    intro z hz
    rw [symm, show dot d z = _ from linear 1 x (-1) y z, h z hz]
    grind)
  by_cases eq : d = fun _ => 0
  · funext i
    have hi := congrFun eq i
    simp [d, lin] at hi
    omega
  · exact False.elim ((Int.ne_of_gt (Configuration.dot_pos eq)) hz)

def Box (n : Nat) (x : V) : Prop := ∀ i, -(n : Int) ≤ x i ∧ x i ≤ (n : Int)

theorem uniformBound {α : Type} (s : List α) (f : α → Int) :
    ∃ C : Nat, ∀ v ∈ s, -(C : Int) ≤ f v ∧ f v ≤ (C : Int) := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨C, hc⟩ := ih
    refine ⟨C + (f a).natAbs, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := hc _ hb
      omega

section Lists
variable {α β : Type}

theorem map_unique {l : List α} (hl : l.Nodup) (f : α → β)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (@fun a b ha hb ne eq => ne (inj a ha b hb eq)) hl

theorem flat_unique {l : List α} (hl : l.Nodup) (f : α → List β)
    (uniq : ∀ a ∈ l, (f a).Nodup)
    (dis : ∀ a ∈ l, ∀ b ∈ l, ∀ v ∈ f a, v ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨uniq, List.Pairwise.imp_of_mem ?_ hl⟩
  intro a b ha hb ne v hv w hw eq
  subst w
  exact ne (dis a ha b hb v hv hw)

theorem flat_len (l : List α) (f : α → List β)
    (n : Nat) (h : ∀ a ∈ l, (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) h,
    List.map_const', List.sum_replicate_nat]

theorem flat_bound (l : List α) (f : α → List β)
    (n : Nat) (h : ∀ a ∈ l, (f a).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))) (h _ (by simp))

def words (s : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => s.flatMap fun a => (words s k).map (a :: ·)

theorem wordlen (s : List α) (k : Nat) : (words s k).length = s.length ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, Nat.pow_succ']
    exact flat_len _ _ _ (fun a _ => by rw [List.length_map, ih])

theorem wordMem {l u : List α} (sub : l ⊆ u) : l ∈ words u l.length := by
  induction l with
  | nil => simp [words]
  | cons a l ih =>
    have p := List.cons_subset.mp sub
    exact List.mem_flatMap.mpr ⟨a, p.1, List.mem_map.mpr ⟨l, ih p.2, rfl⟩⟩

def intervals (c : Nat) : List Int := (List.range (2*c+1)).map (fun n : Nat => (n : Int) - c)
theorem inInterval {c : Nat} {a : Int} (lo : -(c:Int) ≤ a) (hi : a ≤ (c:Int)) :
    a ∈ intervals c := by
  apply List.mem_map.mpr
  exact ⟨(a+c).toNat, by rw [List.mem_range]; omega, by omega⟩

theorem boundedImage {s : List V} (nd : s.Nodup) {c : Nat} (l : List α)
    (f : V → α → Int)
    (small : ∀ x ∈ s, ∀ i ∈ l, -(c:Int) ≤ f x i ∧ f x i ≤ (c:Int))
    (inj : ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ l, f x i = f y i) → x = y) :
    s.length ≤ (2*c+1)^l.length := by
  have un := map_unique nd (fun x => l.map (f x))
    (fun x hx y hy h => inj x hx y hy (List.map_inj_left.mp h))
  have sub : s.map (fun x => l.map (f x)) ⊆ words (intervals c) l.length := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have mem : l.map (f x) ⊆ intervals c := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      exact inInterval (small x hx i hi).1 (small x hx i hi).2
    simpa using wordMem mem
  simpa [wordlen, intervals] using un.length_le_of_subset sub

end Lists

theorem image2 {α β γ : Type} {l : List α} {r : List β}
    (hl : l.Nodup) (hr : r.Nodup) (f : α → β → γ)
    (inj : ∀ a ∈ l, ∀ b ∈ r, ∀ c ∈ l, ∀ d ∈ r, f a b = f c d → a = c ∧ b = d) :
    ∃ w : List γ, w.Nodup ∧ w.length = l.length * r.length ∧
      ∀ z ∈ w, ∃ a ∈ l, ∃ b ∈ r, z = f a b := by
  refine ⟨l.flatMap (fun a => r.map (f a)), flat_unique hl _ ?_ ?_,
    flat_len _ _ _ (fun _ _ => List.length_map _), ?_⟩
  · intro a ha
    exact map_unique hr (f a) (fun b hb d hd eq => (inj a ha b hb a ha d hd eq).2)
  · intro a ha c hc z hz hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp hz'
    exact (inj a ha b hb c hc d hd eq.symm).1
  · intro z hz
    obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
    exact ⟨a, ha, b, hb, rfl⟩

/-- Combinations with coefficients 0 through n-1 are distinct by triangularity.
The coordinate bound grows at most linearly with n. -/
theorem tri_combinations (hs : Tri s) :
    ∃ C : Nat, ∀ n : Nat, ∃ l : List V, l.Nodup ∧ l.length = n^s.length ∧
      ∀ x ∈ l, Span s x ∧ Box (C*n) x := by
  induction s with
  | nil =>
    refine ⟨0, fun n => ⟨[fun _ => 0], by simp, by simp, ?_⟩⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact ⟨fun z _ => zero_dot z, by simp [Box]⟩
  | cons x s ih =>
    obtain ⟨outside, tri⟩ := hs
    obtain ⟨C, ih⟩ := ih tri
    obtain ⟨D, bound⟩ := uniformBound (List.finRange 9) x
    refine ⟨D+C, ?_⟩
    intro n
    obtain ⟨l, nd, len, mem⟩ := ih n
    have inj (a : Nat) (_ha : a ∈ List.range n) (b : V) (hb : b ∈ l)
        (c : Nat) (_hc : c ∈ List.range n) (d : V) (hd : d ∈ l)
        (eq : lin a x 1 b = lin c x 1 d) : a = c ∧ b = d := by
      have eqn : a = c := by
        by_cases e : a = c
        · exact e
        apply False.elim
        apply outside
        intro z hz
        have h := congrArg (fun v => dot v z) eq
        simp only [linear, (mem b hb).1 z hz, (mem d hd).1 z hz] at h
        have : ((a:Int) - c) * dot x z = 0 := by grind
        exact (Int.mul_eq_zero.mp this).resolve_left (by omega)
      subst c
      exact ⟨rfl, funext fun i => by
        have h := congrFun eq i
        simp only [lin, Int.one_mul] at h
        omega⟩
    obtain ⟨w, uniq, size, f⟩ :=
      image2 List.nodup_range nd (fun a : Nat => lin a x 1) inj
    refine ⟨w, uniq, by rw [size, List.length_range, len, List.length_cons, Nat.pow_succ'], ?_⟩
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := f v hv
    refine ⟨together _ _ (span_mem (by simp))
      ((mem b hb).1.mono (List.subset_cons_of_subset x (fun _ h => h))), ?_⟩
    intro i
    have a_le : a ≤ n := Nat.le_of_lt (List.mem_range.mp ha)
    have bd := bound i (List.mem_finRange i)
    have d_le : (x i).natAbs ≤ D := by omega
    have mul := Nat.mul_le_mul d_le a_le
    rw [Nat.mul_comm (x i).natAbs, ← Int.natAbs_natCast a, ← Int.natAbs_mul] at mul
    have := (mem b hb).2 i
    rw [Nat.add_mul]
    simp only [lin, Int.one_mul]
    omega

/-- Sums from two orthogonal spans determine both summands.
Taking n larger than the box constant rules out ten or more generators. -/
theorem rank_sum (hs : Tri s) (ht : Tri t) (ho : Orth s t) :
    s.length + t.length ≤ 9 := by
  obtain ⟨A, hA⟩ := tri_combinations hs
  obtain ⟨B, hB⟩ := tri_combinations ht
  let n := (2*(A+B)+1)^9 + 1
  obtain ⟨l, hl, sl, ml⟩ := hA n
  obtain ⟨r, hr, sr, mr⟩ := hB n
  have inj (x : V) (hx : x ∈ l) (y : V) (hy : y ∈ r)
      (x' : V) (hx' : x' ∈ l) (y' : V) (hy' : y' ∈ r)
      (e : lin 1 x 1 y = lin 1 x' 1 y') : x = x' ∧ y = y' := by
    have eq : x = x' := eq_of_orth (ml x hx).1 (ml x' hx').1 (by
      intro z hz
      have a := symm y z
      have b := symm y' z
      have c := orth_span ho (span_mem hz) (mr y hy).1
      have d := orth_span ho (span_mem hz) (mr y' hy').1
      have eq := congrArg (fun w => dot w z) e
      simp only [linear] at eq
      grind)
    subst x'
    exact ⟨rfl, funext fun i => by
      have h := congrFun e i
      simp only [lin, Int.one_mul] at h
      omega⟩
  obtain ⟨w, hw, sw, mw⟩ := image2 hl hr (fun x => lin 1 x 1) inj
  have bd : w.length ≤ (2*((A+B)*n)+1)^9 := by
    have small (z : V) (hz : z ∈ w) : Box ((A+B)*n) z := by
      obtain ⟨x, hx, y, hy, rfl⟩ := mw z hz
      intro i
      have h := (ml x hx).2 i
      have g := (mr y hy).2 i
      rw [Nat.add_mul]
      simp only [lin, Int.one_mul]
      omega
    simpa only [List.length_finRange] using
      boundedImage hw (List.finRange 9) (fun v => v)
       (fun v hv i _ => small v hv i)
       (fun _ _ _ _ eq => funext fun i => eq i (List.mem_finRange i))
  rw [sw, sl, sr, ← Nat.pow_add] at bd
  have pos : n > 0 := Nat.succ_pos _
  by_cases le : s.length + t.length ≤ 9
  · exact le
  have high := Nat.le_trans (Nat.pow_le_pow_right pos
    (show 9+1 ≤ s.length + t.length by omega)) bd
  have b : 2*((A+B)*n)+1 ≤ n*(2*(A+B)+1) := by
    rw [Nat.mul_comm n, Nat.succ_mul (2*(A+B)), Nat.mul_assoc]
    exact Nat.add_le_add_left pos _
  have h := Nat.le_trans high (Nat.pow_le_pow_left b 9)
  rw [Nat.pow_succ, Nat.mul_pow] at h
  have k := Nat.le_of_mul_le_mul_left h (Nat.pow_pos pos)
  unfold n at k
  omega

theorem rank (hs : Tri s) : s.length ≤ 9 :=
  rank_sum hs (t := []) trivial (by simp [Orth])

/-- Remove an arbitrary fixed constant from exponential bounds. -/
private theorem absorb {u v C : Nat} (pos : 0 < v)
    (bd : ∀ k : Nat, u^k ≤ C * v^k) : u ≤ v := by
  by_cases ok : u ≤ v
  · exact ok
  have step (k : Nat) : (v+k)*v^k ≤ v*u^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have sub : (v+(k+1))*v ≤ (v+k)*u := by
        apply Nat.le_trans _ (Nat.mul_le_mul_left (v+k) (show v+1 ≤ u by omega))
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.succ_mul (v+k)]
        omega
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        _ = ((v+(k+1))*v)*v^k := by rw [Nat.mul_right_comm, Nat.mul_assoc]
        _ ≤ ((v+k)*u)*v^k := Nat.mul_le_mul_right _ sub
        _ = ((v+k)*v^k)*u := Nat.mul_right_comm _ _ _
        _ ≤ (v*u^k)*u := Nat.mul_le_mul_right _ ih
        _ = _ := Nat.mul_assoc _ _ _
  let k := v*C+1
  have h := Nat.le_trans (step k) (Nat.mul_le_mul_left _ (bd k))
  rw [← Nat.mul_assoc v C] at h
  have := Nat.le_of_mul_le_mul_right h (Nat.pow_pos pos)
  unfold k at this
  omega

def residue (x : V) : V := fun i => x i % 10
def quotient (x : V) : V := fun i => x i / 10
def diff (x y : V) : V := lin 1 x (-1) y

/-- Representatives of distinct residues yield distinct base-ten vector sums.
The dot products with each fixed generator are bounded by C times 10^k. -/
private theorem digit_words (g l : List V) (nd : l.Nodup)
    (sep : ∀ x ∈ l, ∀ y ∈ l, residue x = residue y → x = y)
    (inside : ∀ x ∈ l, Span g x) :
    ∃ C : Nat, ∀ k : Nat, ∃ w : List V, w.Nodup ∧ w.length = l.length^k ∧
      ∀ x ∈ w, Span g x ∧ ∀ z ∈ g, (dot x z).natAbs ≤ C * 10^k - C := by
  obtain ⟨C, hc⟩ := uniformBound (l.flatMap fun x => g.map (dot x)) id
  have bound (x : V) (hx : x ∈ l) (z : V) (hz : z ∈ g) : (dot x z).natAbs ≤ C := by
    have h := hc (dot x z) <| List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨z,hz,rfl⟩⟩
    simp only [id_eq] at h
    omega
  refine ⟨C, ?_⟩
  intro k
  induction k with
  | zero =>
    refine ⟨[fun _ => 0], by simp, by simp, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨fun z _ => zero_dot z, by simp [zero_dot]⟩
  | succ k ih =>
    obtain ⟨w, hw, len, mem⟩ := ih
    have inj (x : V) (hx : x ∈ l) (a : V) (_ha : a ∈ w)
        (y : V) (hy : y ∈ l) (b : V) (_hb : b ∈ w)
        (eq : lin 1 x 10 a = lin 1 y 10 b) : x = y ∧ a = b := by
      have h (i) := congrFun eq i
      have e : x = y := sep x hx y hy (by
        funext i
        have hi := h i
        simp only [lin, Int.one_mul] at hi
        unfold residue
        omega)
      subst y
      refine ⟨rfl, funext fun i => ?_⟩
      have hi := h i
      simp only [lin, Int.one_mul] at hi
      omega
    obtain ⟨t, ht, size, mt⟩ := image2 nd hw (fun x => lin 1 x 10) inj
    refine ⟨t, ht, by rw [size, len, Nat.pow_succ'], ?_⟩
    intro y hy
    obtain ⟨x,hx,a,ha,rfl⟩ := mt y hy
    refine ⟨together _ _ (inside _ hx) (mem _ ha).1, ?_⟩
    intro z hz
    have b := bound x hx z hz
    have p := (mem a ha).2 z hz
    have cp := Nat.mul_le_mul_left C (show 1 ≤ 10^k from Nat.pow_pos (by decide))
    rw [Nat.mul_one] at cp
    rw [linear, Int.one_mul, Nat.pow_succ, ← Nat.mul_assoc]
    omega

/-- On the span the dot products with the generators determine the vector.
Thus the number of length-k words is at most a fixed multiple of 10^(d k). -/
theorem residue_bound (g l : List V) (nd : l.Nodup)
    (sep : ∀ x ∈ l, ∀ y ∈ l, residue x = residue y → x = y)
    (inside : ∀ x ∈ l, Span g x) : l.length ≤ 10^g.length := by
  obtain ⟨C, hw⟩ := digit_words g l nd sep inside
  apply absorb (C := (2*C+1)^g.length) (Nat.pow_pos (by decide))
  intro k
  obtain ⟨w, uniq, size, mw⟩ := hw k
  have small (x : V) (hx : x ∈ w) (z : V) (hz : z ∈ g) :
      -((C*10^k : Nat):Int) ≤ dot x z ∧ dot x z ≤ ((C*10^k : Nat):Int) := by
    have := (mw x hx).2 z hz
    omega
  have bd := boundedImage uniq g dot small (fun _ hx _ hy h =>
    eq_of_orth (mw _ hx).1 (mw _ hy).1 h)
  have one : 1 ≤ 10^k := Nat.pow_pos (by decide)
  have b : 2*(C*10^k)+1 ≤ (2*C+1)*10^k := by
    rw [Nat.succ_mul (2*C), Nat.mul_assoc]
    exact Nat.add_le_add_left one _
  have h := Nat.le_trans bd (Nat.pow_le_pow_left b g.length)
  rw [size, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul] at h
  exact h

/-- e records a strict threshold 10^(e+1) for the largest coordinate. -/
abbrev Tag := Nat × V

def axes (g : List Tag) : List V := g.map Prod.snd
def short (g : List Tag) (e : Nat) := axes (g.filter fun a => decide (a.1 ≤ e))
def Near (d : Nat) (x : V) := ∀ i, -((10^d : Nat):Int) < x i ∧ x i < ((10^d : Nat):Int)
/-- For every scale, the generators chosen so far span all short vectors. -/
def Ladder (g : List Tag) (d : Nat) :=
  ∀ e < d, ∀ x, Span (axes g) x → Near (e+1) x → Span (short g e) x

def cap (g : List Tag) (d : Nat) := (g.map (fun a => 10^(d-a.1))).prod

theorem cap_succ (g : List Tag) (d : Nat) :
    cap g (d+1) = 10^(short g d).length * cap g d := by
  unfold cap short axes
  induction g with
  | nil => simp
  | cons a g ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    by_cases h : a.1 ≤ d
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons,
        List.length_cons]
      rw [show d+1-a.1 = d-a.1+1 by omega, Nat.pow_succ 10 (d-a.1), Nat.pow_succ]
      ac_rfl
    · simp [h, show d+1-a.1=0 by omega, show d-a.1=0 by omega]

theorem reps (l : List V) :
    ∃ r : List V, r ⊆ l ∧ r.Nodup ∧
       (∀ x ∈ r, ∀ y ∈ r, residue x = residue y → x = y) ∧
       (∀ x ∈ l, ∃ y ∈ r, residue x = residue y) := by
  classical
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨r, sub, nd, sep, cover⟩ := ih
    by_cases h : ∃ y ∈ r, residue a = residue y
    · exact ⟨r, List.subset_cons_of_subset a sub, nd, sep,
        by rw [List.forall_mem_cons]; exact ⟨h,cover⟩⟩
    have notIn : a ∉ r := fun e => h ⟨a,e,rfl⟩
    refine ⟨a :: r, List.cons_subset_cons a sub, List.nodup_cons.mpr ⟨notIn,nd⟩, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      grind
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨x,by simp,rfl⟩
      obtain ⟨y,hy,e⟩ := cover _ hx
      exact ⟨y,List.mem_cons_of_mem a hy,e⟩

theorem local_residues (g r : List V) (nd : r.Nodup)
    (sep : ∀ x ∈ r, ∀ y ∈ r, residue x = residue y → x = y)
    (bound : ∀ x ∈ r, ∀ y ∈ r, Span g (diff x y)) : r.length ≤ 10^g.length := by
  cases r with
  | nil => simp
  | cons a r =>
    let f := fun x => diff x a
    have eq (x y : V) (h : residue (f x) = residue (f y)) : residue x = residue y := by
      funext i
      have hi := congrFun h i
      simp only [residue, f, diff, lin, Int.one_mul, Int.neg_mul] at hi ⊢
      omega
    have n := map_unique nd f (fun x hx y hy e => sep _ hx _ hy (eq x y (congrArg residue e)))
    rw [← List.length_map f (as := a :: r)]
    apply residue_bound g _ n
    · intro x hx y hy h
      obtain ⟨x,hhx,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,hhy,rfl⟩ := List.mem_map.mp hy
      exact congrArg f (sep x hhx y hhy (eq x y h))
    · intro x hx
      obtain ⟨x,hhx,rfl⟩ := List.mem_map.mp hx
      exact bound _ hhx a (by simp)

/-- Within each decimal residue class divide by ten and round down.
Differences divide exactly, hence stay in the span. Subtracting an anchor
before counting classes allows the short generators alone to control the count. -/
theorem packing (g : List Tag) (d : Nat) (lad : Ladder g d)
    (s : List V) (nd : s.Nodup)
    (bound : ∀ x ∈ s, ∀ y ∈ s, Span (axes g) (diff x y) ∧ Near d (diff x y)) :
    s.length ≤ cap g d := by
  classical
  induction d generalizing s with
  | zero =>
    have eq (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ s) : x = y := by
      funext i
      have h := (bound _ hx _ hy).2 i
      simp [diff,lin] at h
      omega
    have one : cap g 0 = 1 := by
      clear lad bound
      unfold cap
      induction g <;> simp_all
    rw [one]
    cases s with
    | nil => simp
    | cons a s =>
      have sub : a :: s ⊆ [a] := fun x hx => List.mem_singleton.mpr (eq _ hx _ (by simp))
      exact nd.length_le_of_subset sub
  | succ d ih =>
    obtain ⟨r, sub, ndr, sep, cover⟩ := reps s
    have count := local_residues (short g d) r ndr sep (fun x hx y hy =>
      let h := bound x (sub hx) y (sub hy)
      lad _ (Nat.lt_succ_self d) _ h.1 h.2)
    let block := fun a => s.filter (fun x => decide (residue x = residue a))
    have all : s ⊆ r.flatMap block := by
      intro x hx
      obtain ⟨y,hy,e⟩ := cover x hx
      exact List.mem_flatMap.mpr ⟨y,hy,List.mem_filter.mpr ⟨hx,decide_eq_true e⟩⟩
    rw [cap_succ]
    apply Nat.le_trans (nd.length_le_of_subset all)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
    apply flat_bound
    intro a _
    have eq (x : V) (hx : x ∈ block a) (y : V) (hy : y ∈ block a) :
        diff x y = lin 10 (diff (quotient x) (quotient y)) 0 y := by
      have e : residue x = residue y := (of_decide_eq_true (List.mem_filter.mp hx).2).trans
          (of_decide_eq_true (List.mem_filter.mp hy).2).symm
      funext i
      have hi := congrFun e i
      simp only [diff,lin,quotient,residue, Int.one_mul,Int.zero_mul,Int.neg_mul] at hi ⊢
      omega
    rw [← List.length_map quotient (as := block a)]
    apply ih (fun e he => lad e (by omega))
    · apply map_unique (List.filter_sublist.nodup nd)
      intro x hx y hy h
      funext i
      have hi := congrFun (eq x hx y hy) i
      rw [h] at hi
      simp [diff,lin] at hi
      omega
    intro x hx y hy
    obtain ⟨x,hhx,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hhy,rfl⟩ := List.mem_map.mp hy
    have b := bound x (List.mem_filter.mp hhx).1 y (List.mem_filter.mp hhy).1
    rw [eq _ hhx _ hhy] at b
    constructor
    · intro z hz
      have e := b.1 z hz
      rw [linear] at e
      omega
    · intro i
      have hi := b.2 i
      simp only [lin, Int.zero_mul, Nat.pow_succ, Int.natCast_mul, Int.cast_ofNat_Int] at hi
      omega

/-- Successively adjoin short integral vectors outside the previous span.
The recursion stops after at most nine adjunctions. -/
def Eligible (s : List V) (d : Nat) (a : Tag) :=
  a.1 < d ∧ Near (a.1+1) a.2 ∧ Span s a.2

theorem advance (s : List V) (e : Nat) (g : List Tag)
    (tri : Tri (axes g)) (ok : ∀ a ∈ g, Eligible s (e+1) a) :
    ∃ h : List Tag, g ⊆ h ∧ Tri (axes h) ∧ (∀ a ∈ h, Eligible s (e+1) a) ∧
      ∀ x, Span s x → Near (e+1) x → Span (axes h) x := by
  classical
  by_cases done : ∀ x, Span s x → Near (e+1) x → Span (axes g) x
  · exact ⟨g, fun _ h => h, tri, ok, done⟩
  have next : ∃ x, Span s x ∧ Near (e+1) x ∧ ¬Span (axes g) x := by
    apply Classical.byContradiction
    intro h
    exact done (fun x hx he => Classical.byContradiction fun hn => h ⟨x,hx,he,hn⟩)
  obtain ⟨x,hx,he,hn⟩ := next
  have tri' : Tri (axes ((e,x)::g)) := ⟨hn,tri⟩
  have ok' : ∀ a ∈ (e,x)::g, Eligible s (e+1) a :=
    List.forall_mem_cons.mpr ⟨⟨Nat.lt_succ_self e,he,hx⟩,ok⟩
  have len : g.length + 1 ≤ 9 := by simpa [axes] using rank tri'
  obtain ⟨h,sub,ht,elig,res⟩ := advance s e ((e,x)::g) tri' ok'
  exact ⟨h,fun _ ha => sub (List.mem_cons_of_mem _ ha), ht,elig,res⟩
termination_by 9 - g.length
decreasing_by simp only [List.length_cons]; omega

theorem build (s : List V) (d : Nat) :
    ∃ g : List Tag, Tri (axes g) ∧ (∀ a ∈ g, Eligible s d a) ∧
      ∀ e < d, ∀ x, Span s x → Near (e+1) x → Span (short g e) x := by
  induction d with
  | zero => exact ⟨[],trivial,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨g,tri,ok,ready⟩ := ih
    have ok' (a) (ha : a ∈ g) : Eligible s (d+1) a :=
      ⟨Nat.lt_succ_of_lt (ok a ha).1,(ok a ha).2⟩
    obtain ⟨h,sub,ht,elig,res⟩ := advance s d g tri ok'
    refine ⟨h,ht,elig,?_⟩
    intro e he x hx small
    by_cases last : e = d
    · subst e
      have all : short h d = axes h := by
        have filt : h.filter (fun a => decide (a.1 ≤ d)) = h := by
          apply List.filter_eq_self.mpr
          intro a ha
          exact decide_eq_true (Nat.le_of_lt_succ (elig _ ha).1)
        rw [short,filt]
      rw [all]
      exact res x hx small
    · apply (ready e (by omega) x hx small).mono
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨sub (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩, rfl⟩

theorem spans (s : List V) (n : Nat) (small : ∀ x ∈ s, Near (n+1) x) :
    ∃ g : List Tag, Tri (axes g) ∧ Ladder g (n+1) ∧
      (∀ a ∈ g, Eligible s (n+1) a) ∧ (∀ x ∈ s, Span (axes g) x) := by
  obtain ⟨g,tri,ok,ready⟩ := build s (n+1)
  have contain : ∀ y ∈ axes g, Span s y := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (ok a ha).2.2
  refine ⟨g,tri,fun e he x hx => ready e he x (hx.trans contain),ok,?_⟩
  intro x hx
  apply (ready n (Nat.lt_succ_self _) _ (span_mem hx) (small x hx)).mono
  exact (List.filter_sublist.map _).subset

/-- A finite list containing every possible generator of scale e. -/
def vectors (e : Nat) : List V :=
  (words (intervals (10^(e+1))) 9).map (fun w i => w[i.val]?.getD 0)

theorem vec_mem {e : Nat} (h : Near (e+1) x) : x ∈ vectors e := by
  let l := (List.finRange 9).map x
  have sub : l ⊆ intervals (10^(e+1)) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact inInterval (Int.le_of_lt (h i).1) (Int.le_of_lt (h i).2)
  refine List.mem_map.mpr ⟨l, by simpa [l] using wordMem sub, ?_⟩
  funext i
  simp [l, List.getElem_finRange]

/-- Generator choices times the tenth power of the contribution to the cap. -/
theorem vec_bound {d e : Nat} (h : e < d) :
    (vectors e).length * (10^(d-e))^10 ≤ 10^18 * (10^d)^10 := by
  simp only [vectors, intervals, List.length_map, wordlen, List.length_range]
  have b : 2*10^(e+1)+1 ≤ 10^2*10^e := by
    have p : 0 < 10^e := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 9))
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_mul,
    ← Nat.pow_add, ← Nat.pow_mul 10 d]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

variable {α : Type}

noncomputable def pool (u : List α) (v : α → V) (g : List Tag) : List α := by
  classical
  exact u.filter (fun a => decide (Span (axes g) (v a)))

theorem pool_mem {u : List α} {v : α → V} {g : List Tag} {a : α} :
    a ∈ pool u v g ↔ a ∈ u ∧ Span (axes g) (v a) := by
  classical
  simp [pool]

theorem within {n : Nat} (h : Box (10^n) x) : Near (n+1) x := by
  intro i
  have := h i
  rw [Nat.pow_succ, Int.natCast_mul]
  have p : 0 < 10^n := Nat.pow_pos (by decide)
  omega

theorem pool_bound {u : List α} {v : α → V} {n : Nat}
    (hu : u.Nodup) (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Box (10^n) (v a)) (g : List Tag) (h : Ladder g (n+1)) :
    (pool u v g).length ≤ cap g (n+1) := by
  classical
  have sub : pool u v g ⊆ u := fun _ ha => (pool_mem.mp ha).1
  have un : (pool u v g).Nodup := List.filter_sublist.nodup hu
  rw [← List.length_map v]
  apply packing _ _ h _ (map_unique un v (fun a ha b hb => inj a (sub ha) b (sub hb)))
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  refine ⟨together _ _ (pool_mem.mp ha).2 (pool_mem.mp hb).2, ?_⟩
  intro i
  have left := bd a (sub ha) i
  have right := bd b (sub hb) i
  simp only [Nat.pow_succ, Int.natCast_mul, diff, lin, Int.one_mul]
  have p : 0 < 10^n := Nat.pow_pos (by decide)
  omega

def rate (d : Nat) := d * (10^18 * (10^d)^10)

/-- Each recursion step chooses a scale and an integral generator.
The leaves produce all ordered ten-tuples in their common span. -/
noncomputable def branches (u : List α) (v : α → V) (d : Nat) :
    Nat → List Tag → List (List α)
  | 0, g => by
    classical
    exact if Ladder g d then words (pool u v g) 10 else []
  | k+1, g => (List.range d).flatMap fun e =>
    (vectors e).flatMap fun x => branches u v d k (g ++ [(e,x)])

theorem branch_size {u : List α} {v : α → V} {n : Nat}
    (hu : u.Nodup) (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Box (10^n) (v a)) (k : Nat) (g : List Tag) :
    (branches u v (n+1) k g).length ≤ rate (n+1)^k * (cap g (n+1))^10 := by
  classical
  induction k generalizing g with
  | zero =>
    rw [branches,Nat.pow_zero,Nat.one_mul]
    split
    · rename_i h
      rw [wordlen]
      exact Nat.pow_le_pow_left (pool_bound hu inj bd g h) _
    · exact Nat.zero_le _
  | succ k ih =>
    let C := (10^18 * (10^(n+1))^10) * (rate (n+1)^k * cap g (n+1)^10)
    rw [branches]
    apply Nat.le_trans (flat_bound _ _ C ?_)
    · rw [List.length_range, Nat.pow_succ, rate]
      unfold C rate
      exact Nat.le_of_eq (by ac_rfl)
    intro e he
    let b := (10^(n+1-e))^10 * (rate (n+1)^k * cap g (n+1)^10)
    apply Nat.le_trans (flat_bound _ _ b ?_)
    · unfold b
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (vec_bound (List.mem_range.mp he))
    intro x _
    apply Nat.le_trans (ih _)
    unfold b cap
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,List.map_nil,
      List.prod_nil,Nat.mul_one,Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)

theorem branch_mem {u : List α} {v : α → V} {d : Nat} {l : List α}
    (length : l.length = 10) (sub : l ⊆ u) (g h : List Tag)
    (lad : Ladder (g++h) d) (ok : ∀ a ∈ h, Eligible (l.map v) d a)
    (contain : ∀ x ∈ l.map v, Span (axes (g++h)) x) :
    l ∈ branches u v d h.length g := by
  classical
  induction h generalizing g with
  | nil =>
    rw [List.append_nil] at lad
    rw [List.append_nil] at contain
    have h : l ⊆ pool u v g := fun i hi =>
      pool_mem.mpr ⟨sub hi,contain _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩
    rw [List.length_nil,branches,ite_eq_left lad]
    simpa only [length] using wordMem h
  | cons a h ih =>
    obtain ⟨he,hn,_⟩ := ok a (by simp)
    rw [List.length_cons,branches]
    refine List.mem_flatMap.mpr ⟨a.1,List.mem_range.mpr he,List.mem_flatMap.mpr
      ⟨a.2,vec_mem hn,?_⟩⟩
    apply ih
    · simpa using lad
    · exact fun b hb => ok b (List.mem_cons_of_mem _ hb)
    · simpa using contain

theorem encode {u : List α} {v : α → V} {n : Nat}
    (bd : ∀ a ∈ u, Box (10^n) (v a)) {l : List α}
    (len : l.length = 10) (sub : l ⊆ u) :
    ∃ g : List Tag, Tri (axes g) ∧ (∀ x ∈ axes g, Span (l.map v) x) ∧
      l ∈ branches u v (n+1) g.length [] := by
  have small (x : V) (hx : x ∈ l.map v) : Near (n+1) x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact within (bd _ (sub ha))
  obtain ⟨g,tri,lad,ok,contain⟩ := spans _ n small
  refine ⟨g,tri,?_,branch_mem len sub [] g lad ok contain⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (ok _ ha).2.2

variable [DecidableEq α]

/-- Potential supports include all degree-ten lists in the two spans.
Allowing repetitions and forgetting cross constraints here is an upper bound. -/
noncomputable def candidates (u : List α) (v : α → V) (d : Nat) : List (List α) :=
  (List.range 10).flatMap fun a =>
    (List.range (10-a)).flatMap fun b =>
      (branches u v d a []).flatMap fun l =>
        (branches u v d b []).map fun r => canonical u (l++r)

theorem canonical_recover {u l a : List α} (hu : u.Nodup) (sub : a.Sublist u)
    (p : a.Perm l) : canonical u l = a := by
  have can := canonical_perm hu (p.nodup (sub.nodup hu)) (p.symm.subset.trans sub.subset)
  have eq : a.filter (fun x => decide (x ∈ l)) = a := by
    apply List.filter_eq_self.mpr
    exact fun x hx => decide_eq_true (p.subset hx)
  have s := sub.filter (fun x => decide (x ∈ l))
  rw [eq] at s
  exact (s.eq_of_length (p.length_eq.trans can.length_eq.symm)).symm

theorem covers {u : List α} {n : Nat} (v : α → V)
    (hu : u.Nodup) (bd : ∀ a ∈ u, Box (10^n) (v a)) :
    bicliques u v ⊆ candidates u v (n+1) := by
  classical
  intro z hz
  obtain ⟨hz,h⟩ := List.mem_filter.mp hz
  have sub := (mem_layer.mp hz).1
  obtain ⟨l,r,p,ll,lr,edges⟩ := of_decide_eq_true h
  obtain ⟨sl,sr⟩ := List.append_subset.mp (p.symm.subset.trans sub.subset)
  obtain ⟨g,gt,cg,mg⟩ := encode bd ll sl
  obtain ⟨h,ht,ch,mh⟩ := encode bd lr sr
  have cross : Orth (l.map v) (r.map v) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact edges _ ha _ hb
  have rs := rank_sum gt ht (fun x hx y hy => orth_span cross (cg x hx) (ch y hy))
  simp only [axes,List.length_map] at rs
  exact List.mem_flatMap.mpr ⟨g.length,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨h.length,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨l,mg,List.mem_map.mpr ⟨r,mh,canonical_recover hu sub p⟩⟩⟩⟩

theorem supports {u : List α} {n : Nat} (v : α → V) (hu : u.Nodup)
    (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Box (10^n) (v a)) :
    (bicliques u v).length ≤ 100 * rate (n+1)^9 := by
  have un : (bicliques u v).Nodup := List.filter_sublist.nodup (layer_nodup hu _)
  apply Nat.le_trans (un.length_le_of_subset (covers v hu bd))
  unfold candidates
  apply Nat.le_trans (flat_bound _ _ (10 * rate (n+1)^9) ?_)
  · rw [List.length_range, ← Nat.mul_assoc]
    exact Nat.le_refl _
  intro a _
  apply Nat.le_trans (flat_bound _ _ (rate (n+1)^9) ?_)
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  intro b hb
  have size (k : Nat) : (branches u v (n+1) k []).length ≤ rate (n+1)^k := by
    simpa [cap] using branch_size hu inj bd k []
  apply Nat.le_trans (flat_bound _ _ (rate (n+1)^b) ?_)
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (size a))
    rw [← Nat.pow_add]
    have p : 0 < rate (n+1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.pow_pos (by decide))
        (Nat.pow_pos (Nat.pow_pos (by decide))))
    have := List.mem_range.mp hb
    exact Nat.pow_le_pow_right p (by omega)
  · intro l _
    rw [List.length_map]
    exact size b

theorem decimal {n : Nat} (h : n+1 ≤ 10^7) :
    100 * rate (n+1)^9 ≤ 10^400 * (10^n)^90 := by
  have p := Nat.mul_le_mul_right (10^18 * (10^(n+1))^10) h
  rw [rate, show 100 = (10:Nat)^2 by decide]
  apply Nat.le_trans (Nat.mul_le_mul_left (10^2) (Nat.pow_le_pow_left p 9))
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem estimate {α : Type} [DecidableEq α] {u : List α} {n : Nat}
    (he : n+1 ≤ 10^7) (hu : u.Nodup) (v : α → Configuration.Vector9)
    (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Box (Selection.pow10 n) (v a)) :
    (bicliques u v).length ≤ Selection.pow10 400 * (Selection.pow10 n)^90 := by
  unfold Selection.pow10 at bd ⊢
  exact Nat.le_trans (supports (n := n) v hu inj bd) (decimal (n := n) he)

end PointCount.Bipartite

namespace PointCount

open Selection Configuration

/-- Upper bound for the supports used by rational_count. Only injectivity
and the coordinate box are needed, so the same bound applies before sieving. -/
theorem bicliques_upper {α : Type} [DecidableEq α] {u : List α}
    (hu : u.Nodup) (v : α → Vector9)
    (inj : ∀ a ∈ u, ∀ b ∈ u, v a = v b → a = b)
    (bd : ∀ a ∈ u, Bipartite.Box (pow10 4000000) (v a)) :
    (bicliques u v).length ≤ pow10 400 * (pow10 4000000)^90 :=
  Bipartite.estimate (n := 4000000) (by decide) hu v inj bd

end PointCount
