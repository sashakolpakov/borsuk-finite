import PointCount.Sieve

/-!
An upper bound for the sieve by two reversible translations.
For each admissible x and 0 ≤ t < M/2 first add the least residues of t v.
The new scalar product with v is still 1 modulo M, and the squared norm
is 2t modulo M. Then add an integer 0 ≤ s < M to coordinate 2 (indexing
from zero). Its scalar product with v determines s. The enlarged box
therefore contains a distinct point for each choice of x, t and s.
-/

namespace PointCount.Sieve

open Configuration

variable {M N : Nat} {u v x y : Vector9}

private theorem mod_add {m a b c d : Int} (ab : a % m = b % m) (cd : c % m = d % m) :
    (a+c) % m = (b+d) % m := by rw [Int.add_emod, ab, cd, ← Int.add_emod]

private theorem mod_mul {m a b c d : Int} (ab : a % m = b % m) (cd : c % m = d % m) :
    (a*c) % m = (b*d) % m := by rw [Int.mul_emod, ab, cd, ← Int.mul_emod]

private theorem dot_comm (a b : Vector9) : dot a b = dot b a := by
  simp only [dot, Int.mul_comm]

/-- The first tag uses bounded shifts even if the entries of v are huge. -/
private def shift (M : Nat) (v : Vector9) (t : Nat) (x : Vector9) : Vector9 :=
  fun i => x i + (t : Int) * v i % M

private theorem shift_dot (M : Nat) (v : Vector9) (t : Nat) (x y : Vector9) :
    dot (shift M v t x) y % M = (dot x y + (t : Int) * dot v y) % M := by
  unfold dot
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Eq.trans (mod_add (mod_mul (Int.add_emod_emod _ _ _) rfl) ih) ?_
    congr 1
    grind

private theorem linear (hx : Admissible M N u v x) :
    dot x v % M = (1 : Int) % M :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hx.2.2.2.1)

private theorem shift_linear (hv : (M : Int) ∣ dot v v) (hx : Admissible M N u v x) (t : Nat) :
    dot (shift M v t x) v % M = (1 : Int) % M := by
  rw [shift_dot]
  have zero : dot v v % M = (0 : Int) % M := by
    rw [Int.emod_eq_zero_of_dvd hv, Int.zero_emod]
  simpa only [Int.mul_zero, Int.add_zero] using
    mod_add (linear hx) (mod_mul (rfl : (t : Int) % M = (t : Int) % M) zero)

private theorem shift_norm (hv : (M : Int) ∣ dot v v) (hx : Admissible M N u v x) (t : Nat) :
    dot (shift M v t x) (shift M v t x) % M = (2 * (t : Int)) % M := by
  have div : (M : Int) ∣ dot x x :=
    Int.dvd_trans (Int.dvd_mul_left _ _) hx.2.2.2.2.2
  have zero : dot x x % M = (0 : Int) % M := by
    rw [Int.emod_eq_zero_of_dvd div, Int.zero_emod]
  have selfEq : (t : Int) % M = (t : Int) % M := rfl
  have first : dot x (shift M v t x) % M = (t : Int) % M := by
    rw [dot_comm, shift_dot, dot_comm v x]
    simpa only [Int.mul_one, Int.zero_add] using mod_add zero (mod_mul selfEq (linear hx))
  rw [shift_dot]
  have second := shift_linear hv hx t
  rw [dot_comm] at second
  rw [Int.two_mul]
  simpa only [Int.mul_one] using mod_add first (mod_mul selfEq second)

private def tag (s : Nat) (x : Vector9) : Vector9 :=
  fun i => x i + if i = 2 then (s : Int) else 0

private theorem tag_dot (s : Nat) (x v : Vector9) :
    dot (tag s x) v = dot x v + s * v 2 := by
  unfold dot
  rw [show List.finRange 9 = [0,1,2,3,4,5,6,7,8] by rfl]
  simp [tag, Int.add_mul]
  omega

private theorem tag_linear (hv : (M : Int) ∣ dot v v) (hx : Admissible M N u v x)
    (s t : Nat) :
    dot (tag s (shift M v t x)) v % M = (1 + (s : Int) * v 2) % M := by
  rw [tag_dot]
  exact mod_add (shift_linear hv hx t) rfl

private theorem unit_cancel (a : Int) (unit : ∃ w : Int, (M : Int) ∣ a * w - 1)
    {s s' : Nat} (hs : s < M) (hs' : s' < M)
    (eq : (1 + (s : Int) * a) % M = (1 + (s' : Int) * a) % M) : s = s' := by
  obtain ⟨w, hw⟩ := unit
  have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  have h₁ : (M : Int) ∣ (1 + s * a - (1 + s' * a)) * w := Int.dvd_mul_of_dvd_left h
  have h₂ : (M : Int) ∣ ((s : Int) - s') * (a * w - 1) := Int.dvd_mul_of_dvd_right hw
  have div : (M : Int) ∣ (s : Int) - s' := by
    have id : (1 + s * a - (1 + s' * a)) * w - ((s : Int) - s') * (a * w - 1) =
        (s : Int) - s' := by grind
    rw [← id]
    exact Int.dvd_sub h₁ h₂
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd div)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at same
  omega

private theorem add_cancel {a b c : Int} (h : a + c = b + c) : a = b := by omega

/-- A pair of bounded tags and the original vector can all be recovered. -/
private theorem inject (hv : (M : Int) ∣ dot v v)
    (unit : ∃ w : Int, (M : Int) ∣ v 2 * w - 1)
    {s s' t t' : Nat} (hs : s < M) (hs' : s' < M) (ht : t < M / 2) (ht' : t' < M / 2)
    (hx : Admissible M N u v x) (hy : Admissible M N u v y)
    (same : tag s (shift M v t x) = tag s' (shift M v t' y)) :
    s = s' ∧ t = t' ∧ x = y := by
  have se : s = s' := by
    apply unit_cancel _ unit hs hs'
    rw [← tag_linear hv hx s t, ← tag_linear hv hy s' t', same]
  subst s'
  have eq : shift M v t x = shift M v t' y := by
    funext i
    exact add_cancel (congrFun same i)
  have te : t = t' := by
    have congr : (2 * (t : Int)) % M = (2 * (t' : Int)) % M := by
      rw [← shift_norm hv hx t, ← shift_norm hv hy t', eq]
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at congr
    omega
  subst t'
  exact ⟨rfl, rfl, funext (fun i => add_cancel (congrFun eq i))⟩

private theorem encoded_mem (hM : 4 ≤ M) (hle : M ≤ N) (s t : Nat) (hs : s < M)
    (hx : Admissible M N u v x) : tag s (shift M v t x) ∈ box (3*N) 9 := by
  apply mem_box.mpr
  intro i
  have lo := Int.emod_nonneg ((t : Int) * v i) (show (M : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos ((t : Int) * v i) (show 0 < (M : Int) by omega)
  have := coord_bounds hx i
  unfold tag shift
  split <;> omega

private def copies {α : Type} (r : Nat) (L : List α) : List (Nat × α) :=
  (List.range r).flatMap fun i => L.map (Prod.mk i)

private theorem mem_copies {α : Type} {r : Nat} {L : List α} {i : Nat} {x : α} :
    (i,x) ∈ copies r L ↔ i < r ∧ x ∈ L := by
  rw [copies, List.mem_flatMap]
  constructor
  · rintro ⟨j,h,mem⟩
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨List.mem_range.mp h, hy⟩
  · rintro ⟨hi,hx⟩
    exact ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem hx⟩

private theorem copies_length {α : Type} (r : Nat) (L : List α) :
    (copies r L).length = r * L.length := by
  rw [copies, List.length_flatMap]
  have h (l : List Nat) :
      (l.map (fun i => (L.map (Prod.mk i)).length)).sum = l.length * L.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.length_map, ih, List.length_cons,
          Nat.succ_mul l.length, Nat.add_comm]
  rw [h, List.length_range]

private theorem copies_nodup {α : Type} (r : Nat) {L : List α} (hL : L.Nodup) :
    (copies r L).Nodup := by
  rw [copies, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ hL
    intro x y ne eq
    exact ne (congrArg Prod.snd eq)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b ne x hx y hy eq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

private theorem amplified (u v : Vector9) (hM : 4 ≤ M) (hle : M ≤ N)
    (hv : (M : Int) ∣ dot v v) (unit : ∃ w : Int, (M : Int) ∣ v 2 * w - 1) :
    M * (M / 2 * (Sieve.universe M N u v).length) ≤ (2*(3*N)+1)^9 := by
  let L := copies M (copies (M/2) (Sieve.universe M N u v))
  let encode : Nat × Nat × Vector9 → Vector9 := fun p => tag p.1 (shift M v p.2.1 p.2.2)
  have triple {s t : Nat} {x : Vector9} (hx : (s,t,x) ∈ L) :
      s < M ∧ t < M / 2 ∧ Admissible M N u v x := by
    simpa only [L, mem_copies, mem_universe] using hx
  have nodup : (L.map encode).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have raw : L.Nodup := copies_nodup _ (copies_nodup _ (universe_nodup _ _ _ _))
    apply List.Pairwise.imp_of_mem _ raw
    rintro ⟨s,t,x⟩ ⟨s',t',y⟩ mem mem' ne eq
    obtain ⟨hs,ht,hx⟩ := triple mem
    obtain ⟨hs',ht',hy⟩ := triple mem'
    obtain ⟨rfl,rfl,rfl⟩ := inject hv unit hs hs' ht ht' hx hy eq
    exact ne rfl
  have sub : L.map encode ⊆ box (3*N) 9 := by
    intro p hp
    obtain ⟨⟨s,t,x⟩,hm,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hs,_,hx⟩ := triple hm
    exact encoded_mem hM hle s t hs hx
  have le := nodup.length_le_of_subset sub
  simpa only [L, List.length_map, copies_length, box_length] using le

/-- The two congruence conditions save a factor of M² in the count. -/
theorem size_upper (u v : Vector9) (hM : 4 ≤ M) (hle : M ≤ N)
    (hv : (M : Int) ∣ dot v v) (unit : ∃ w : Int, (M : Int) ∣ v 2 * w - 1) :
    M^2 * (Sieve.universe M N u v).length ≤ 10^10 * N^9 := by
  let n := (Sieve.universe M N u v).length
  calc
    M^2 * n = M * M * n := by rw [Nat.pow_succ, Nat.pow_one]
    _ ≤ (3*(M/2))*M*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = 3 * (M * (M/2 * n)) := by
      rw [Nat.mul_assoc 3, Nat.mul_comm (M/2) M, Nat.mul_assoc, Nat.mul_assoc]
    _ ≤ 3*(7*N)^9 := Nat.mul_le_mul_left _ (Nat.le_trans
      (amplified u v hM hle hv unit) (Nat.pow_le_pow_left (by omega) _))
    _ ≤ 10^10*N^9 := by
      rw [Nat.mul_pow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

end PointCount.Sieve
