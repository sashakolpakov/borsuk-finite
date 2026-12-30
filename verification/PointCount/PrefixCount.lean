import PointCount.PrefixSieve

/-!
Counting in translated half-open boxes on integral grids. Each list
contains every vector in the indicated box exactly once. Counts use
the unweighted list measure, including for predicates defined by existence.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Bipartite

variable {n m R t k : Nat} {x y o : Vec n}

def codes (t : Nat) : (n : Nat) → List (Fin n → Fin t)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange t).flatMap (fun a => (codes t n).map (Fin.cases a))

theorem codes_length (t n : Nat) : (codes t n).length = t^n := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes, Nat.pow_succ']
    rw [flat_len _ _ (t^n) (fun _ _ => by rw [List.length_map,ih]),List.length_finRange]

theorem codes_mem (d : Fin n → Fin t) : d ∈ codes t n := by
  induction n with
  | zero =>
    have h : d = Fin.elim0 := funext fun i => i.elim0
    rw [codes]
    exact List.mem_singleton.mpr h
  | succ n ih =>
    rw [codes]
    refine List.mem_flatMap.mpr ⟨d 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun j => d j.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

theorem codes_nodup (t n : Nat) : (codes t n).Nodup := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes]
    apply flat_unique (List.nodup_finRange t)
    · intro a _
      apply map_unique ih
      intro x _ y _ h
      funext i
      simpa only [Fin.cases_succ] using congrFun h i.succ
    · intro a _ b _ d ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,e⟩ := List.mem_map.mp hb
      simpa only [Fin.cases_zero] using congrFun e.symm 0

def Inside (o : Vec n) (m : Nat) (x : Vec n) : Prop :=
  ∀ i, o i ≤ x i ∧ x i < o i + (m : Int)

def box (o : Vec n) (m : Nat) : List (Vec n) :=
  (codes m n).map (fun d i => o i + digits d i)

theorem box_length (o : Vec n) (m : Nat) : (box o m).length = m^n := by
  rw [box,List.length_map,codes_length]

theorem mem_box : x ∈ box o m ↔ Inside o m x := by
  constructor
  · intro h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    intro i
    simp only [digits]
    omega
  · intro h
    let d : Fin n → Fin m := fun i => ⟨(x i - o i).toNat, by have := h i; omega⟩
    refine List.mem_map.mpr ⟨d,codes_mem d,?_⟩
    funext i
    simp only [digits,d]
    have := h i
    omega

theorem box_nodup (o : Vec n) (m : Nat) : (box o m).Nodup := by
  apply map_unique (codes_nodup m n)
  intro a _ b _ h
  funext i
  have e := congrFun h i
  simp only [digits] at e
  exact Fin.ext (by omega)

theorem Inside.eq (hx : Inside o m x) (hy : Inside o m y) (h : Cong m x y) : x = y := by
  funext i
  have hx' := hx i
  have hy' := hy i
  have e : (x i - o i) % m = (y i - o i) % m := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show x i - o i - (y i - o i) = x i - y i by omega]
    exact Int.emod_eq_zero_of_dvd (h i)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

def wrap (o : Vec n) (m : Nat) (x : Vec n) : Vec n :=
  fun i => o i + (x i - o i) % m

theorem wrap_inside (hm : 0 < m) (o x : Vec n) : Inside o m (wrap o m x) := by
  intro i
  have h := Int.emod_nonneg (x i - o i) (show (m : Int) ≠ 0 by omega)
  have h' := Int.emod_lt_of_pos (x i - o i) (show 0 < (m : Int) by omega)
  unfold wrap
  omega

theorem wrap_cong (o : Vec n) (m : Nat) (x : Vec n) : Cong m x (wrap o m x) := by
  intro i
  obtain h := Int.emod_add_mul_ediv (x i - o i) m
  exact ⟨(x i-o i) / m, by unfold wrap; omega⟩

theorem wrap_eq (hm : 0 < m) (o : Vec n) (x y : Vec n) :
    wrap o m x = wrap o m y ↔ Cong m x y := by
  constructor
  · intro h
    have g := wrap_cong o m x
    rw [h] at g
    exact g.trans (wrap_cong o m y).symm
  · intro h
    exact (wrap_inside hm o x).eq (wrap_inside hm o y)
      ((wrap_cong o m x).symm.trans (h.trans (wrap_cong o m y)))

theorem digits_inside (d : Fin n → Fin m) : Inside (fun _ => 0) m (digits d) := by
  intro i
  simp only [digits]
  omega

theorem digits_inj {d e : Fin n → Fin m} (h : Cong m (digits d) (digits e)) : d = e := by
  have k := (digits_inside d).eq (digits_inside e) h
  funext i
  have u := congrFun k i
  unfold digits at u
  exact Fin.ext (by omega)

theorem lift_cong (hr : 0 < R) (b₀ : Vec n) (d e : Fin n → Fin t)
    (h : Cong (↑R * ↑t) (plus b₀ R (digits d)) (plus b₀ R (digits e))) : d = e := by
  apply digits_inj
  intro i
  apply Int.dvd_of_mul_dvd_mul_left (a := (R : Int)) (by omega)
  have hv := h i
  unfold plus at hv
  rwa [show b₀ i + ↑R * digits d i - (b₀ i + ↑R * digits e i) =
    ↑R * (digits d i - digits e i) by grind] at hv

noncomputable def select {α : Type} (l : List α) (P : α → Prop) : List α := by
  classical
  exact l.filter (fun x => decide (P x))

theorem mem_select {α : Type} {l : List α} {P : α → Prop} {x : α} :
    x ∈ select l P ↔ x ∈ l ∧ P x := by
  simp only [select,List.mem_filter,decide_eq_true_eq]

theorem select_nodup {α : Type} {l : List α} (h : l.Nodup) (P : α → Prop) :
    (select l P).Nodup := h.sublist List.filter_sublist

noncomputable def count (o : Vec n) (m : Nat) (P : Vec n → Prop) :=
  (select (box o m) P).length

theorem count_congr {P Q : Vec n → Prop} (h : ∀ x, P x ↔ Q x) :
    count o m P = count o m Q := by
  rw [show P = Q from funext (fun x => propext (h x))]

theorem count_image {α : Type} (hm : 0 < m) (o : Vec n) (l : List α) (nd : l.Nodup)
    (f : α → Vec n) (P : Vec n → Prop)
    (inj : ∀ a ∈ l, ∀ b ∈ l, Cong m (f a) (f b) → a = b)
    (hit : ∀ x, P x ↔ ∃ a ∈ l, Cong m x (f a)) : count o m P = l.length := by
  have nodup := map_unique nd (fun a => wrap o m (f a))
    (fun a ha b hb e => inj a ha b hb ((wrap_eq hm o _ _).mp e))
  have perm : (select (box o m) P).Perm (l.map (fun a => wrap o m (f a))) := by
    apply (List.perm_ext_iff_of_nodup (select_nodup (box_nodup o m) P) nodup).mpr
    intro x
    rw [mem_select, mem_box, hit, List.mem_map]
    constructor
    · rintro ⟨hx,a,ha,g⟩
      exact ⟨a,ha,(wrap_inside hm o _).eq hx ((wrap_cong o m _).symm.trans g.symm)⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨wrap_inside hm o _,a,ha,(wrap_cong o m _).symm⟩
  exact perm.length_eq.trans (List.length_map _)

/-- Exact number in any translated box of side R t. -/
theorem count_class (hr : 0 < R) (ht : 0 < t) (o x : Vec n) :
    count o (R*t) (fun y => Cong R y x) = t^n := by
  rw [← codes_length]
  apply count_image (Nat.mul_pos hr ht) o _ (codes_nodup t n) (fun d => plus x R (digits d))
  · intro d _ e _ eq
    rw [Int.natCast_mul] at eq
    exact lift_cong hr x _ _ eq
  · intro y
    rw [grid hr ht, Int.natCast_mul]
    constructor
    · rintro ⟨d,h,_⟩
      exact ⟨d,codes_mem d,h⟩
    · rintro ⟨d,_,h⟩
      exact ⟨d,h,fun e g => lift_cong hr x e d (g.symm.trans h)⟩

/-- An arbitrary predicate tested in a grid of side m is repeated tⁿ
times in a box of side mt, if it is periodic modulo m. -/
theorem count_repeat {P : Vec n → Prop} (hm : 0 < m) (ht : 0 < t) (o b : Vec n)
    (periodic : ∀ x y, Cong m x y → (P x ↔ P y)) :
    count o (m*t) P = count b m P * t^n := by
  let s := select (box b m) P
  have nd : s.Nodup := select_nodup (box_nodup _ _) _
  let l := s.flatMap (fun x => (codes t n).map (fun d => (x,d)))
  have ld : l.Nodup := by
    apply flat_unique nd
    · intro x _
      exact map_unique (codes_nodup _ _) _ (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
    · intro x _ y _ z hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a',_,eq⟩ := List.mem_map.mp hy
      exact (Prod.mk.inj eq.symm).1
  have mem (x : Vec n) (d : Fin n → Fin t) :
      (x,d) ∈ l ↔ Inside b m x ∧ P x := by
    simp [l,s,mem_select,mem_box,codes_mem]
  have len : l.length = count b m P * t^n :=
    flat_len s _ _ (fun _ _ => by rw [List.length_map,codes_length])
  rw [← len]
  apply count_image (Nat.mul_pos hm ht) o l ld (fun p => plus p.1 m (digits p.2))
  · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy h
    simp only [Int.natCast_mul] at h
    have hx' := (mem _ _).mp hx
    have hy' := (mem _ _).mp hy
    have add (z : Vec n) (a : Fin n → Fin t) : Cong m (plus z m (digits a)) z :=
      fun i => ⟨digits a i, by unfold plus; omega⟩
    have eq := hx'.1.eq hy'.1 ((add _ _).symm.trans
      ((h.down (Int.dvd_mul_right _ _)).trans (add _ _)))
    subst y
    rw [lift_cong hm x d e h]
  · intro x
    rw [Int.natCast_mul]
    constructor
    · intro hx
      have v := wrap_cong b m x
      obtain ⟨d,h,_⟩ := (grid hm ht _ _).mp v
      exact ⟨(_,d),(mem _ _).mpr ⟨wrap_inside hm b x,(periodic _ _ v).mp hx⟩,h⟩
    · rintro ⟨⟨y,d⟩,h,g⟩
      have v := (grid hm ht y x).mpr ⟨d,g,fun e t' => lift_cong hm y _ _ (t'.symm.trans g)⟩
      exact (periodic _ _ v).mpr ((mem _ _).mp h).2

end PointCount.Prefix
