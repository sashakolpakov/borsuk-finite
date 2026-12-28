import PointCount.Shift
import PointCount.Coprime

/-!
An elementary lower bound for the height sieve. Two free even
coordinates divided by two form a coprime pair, and the first
coordinate is odd. The two modular corrections preserve all three
properties. At most M² inputs give any final vector.
-/

namespace PointCount.Sieve
open Configuration Shift Coprime

private def product (s : List α) (t : List β) : List (α × β) :=
  s.flatMap (fun a => t.map (fun b => (a,b)))

private theorem product_mem {s : List α} {t : List β} {a : α} {b : β} :
    (a,b) ∈ product s t ↔ a ∈ s ∧ b ∈ t := by
  simp [product]

private theorem product_length (s : List α) (t : List β) :
    (product s t).length = s.length * t.length := by
  induction s with
  | nil => simp [product]
  | cons a s ih =>
    rw [product, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact congrArg (· + t.length) ih

private theorem product_nodup {s : List α} {t : List β} (hs : s.Nodup) (ht : t.Nodup) :
    (product s t).Nodup := by
  rw [product, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) ht
  · apply List.Pairwise.imp _ hs
    intro a b ne x hx y hy eq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1

private theorem count_injection (s : List α) (t : List β) (hs : s.Nodup)
    (f : α → β) (inj : ∀ x y, f x = f y → x = y) (mem : ∀ a ∈ s, f a ∈ t) :
    s.length ≤ t.length := by
  have nd : (s.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) hs
  rw [← List.length_map (f := f)]
  refine nd.length_le_of_subset ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact mem y hy

private abbrev Input := (Fin 7 → Int) × Nat × Nat

private def start (N : Nat) (u : Vector9) (p : Input) : Vector9 := fun i =>
  if hi : i.val < 7 then
    2 * p.1 ⟨i.val,hi⟩ + u i % 2 + (if i = 0 then 2 * ((N : Int)/3) else 0)
  else if i = 7 then 2 * (p.2.1 : Int) else 2 * (p.2.2 : Int)

private theorem start_inj (N : Nat) (u : Vector9) (p q : Input)
    (eq : start N u p = start N u q) : p = q := by
  apply Prod.ext
  · funext i
    have h := congrFun eq ⟨i.val, by omega⟩
    simp only [start, dite_eq_left i.isLt] at h
    have cancel {a b c d : Int} (e : 2*a + c + d = 2*b + c + d) : a = b := by omega
    exact cancel h
  · have ha := congrFun eq 7
    have hb := congrFun eq 8
    change 2 * (p.2.1 : Int) = 2 * (q.2.1 : Int) at ha
    change 2 * (p.2.2 : Int) = 2 * (q.2.2 : Int) at hb
    exact Prod.ext (by omega) (by omega)

variable {M N : Nat} {w : Int} {u v : Vector9}

private theorem start_parity (h : Chart M u v w) (N : Nat) (p : Input) :
    ∀ i, (2 : Int) ∣ start N u p i - u i := by
  intro i
  unfold start
  split
  · split <;> omega
  · split
    · subst i
      have := h.last₁
      omega
    · have hi : i = 8 := by omega
      subst i
      have := h.last₂
      omega

private theorem coordinate_square {a b : Int} (lo : -b ≤ a) (hi : a ≤ b) :
    a*a ≤ b*b := by
  have := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)
  grind

private theorem norm_bounds {x : Vector9} (N : Nat)
    (main : (N : Int) ≤ 2 * x 0 ∧ 4 * x 0 ≤ 3 * (N : Int))
    (tail : ∀ i, i ≠ 0 → -(N : Int) ≤ 10 * x i ∧ 10 * x i ≤ (N : Int)) :
    (N : Int)^2 ≤ 4 * dot x x ∧ dot x x ≤ (N : Int)^2 := by
  have low : (N : Int)^2 ≤ 4 * (x 0 * x 0) := by
    have := coordinate_square (a := (N : Int)) (b := 2 * x 0) (by omega) main.1
    grind
  have high : 16 * (x 0 * x 0) ≤ 9 * (N : Int)^2 := by
    have := coordinate_square (a := 4 * x 0) (b := 3 * (N : Int)) (by omega) main.2
    grind
  have bound (i : Fin 9) (hi : i ≠ 0) :
      0 ≤ x i * x i ∧ 100 * (x i * x i) ≤ (N : Int)^2 := by
    have := coordinate_square (tail i hi).1 (tail i hi).2
    have := Int.sq_nonneg (x i)
    grind
  have h1 := bound 1 (by decide)
  have h2 := bound 2 (by decide)
  have h3 := bound 3 (by decide)
  have h4 := bound 4 (by decide)
  have h5 := bound 5 (by decide)
  have h6 := bound 6 (by decide)
  have h7 := bound 7 (by decide)
  have h8 := bound 8 (by decide)
  rw [dot, show List.finRange 9 = [0,1,2,3,4,5,6,7,8] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem member (h : Chart M u v w) (hl : 1000*M ≤ N)
    {p : Input} (hp : p ∈ product (box (N/1000) 7) (pairs (N/1000))) :
    correct M w (start N u p) v ∈ Sieve.universe M N u v := by
  have large := h.positive
  obtain ⟨hb, hc⟩ := product_mem.mp hp
  obtain ⟨_, ha, _, hd, gc⟩ := pairs_spec.mp hc
  let z := start N u p
  let x := correct M w z v
  have par := start_parity h N p
  obtain ⟨linear, parity, q⟩ := corrected h par
  have prim : Primitive x := by
    refine primitive_of_coprime gc (fixed z (by decide) h.zero₁) (fixed z (by decide) h.zero₂) ?_
    have := parity 0
    have := h.odd
    unfold x z
    omega
  have bounds := mem_box.mp hb
  have main : (N : Int) ≤ 2 * x 0 ∧ 4 * x 0 ≤ 3 * (N : Int) := by
    have mv := movement h z 0
    change z 0 ≤ x 0 ∧ x 0 ≤ z 0 + _ at mv
    have eq : z 0 = 2 * p.1 0 + u 0 % 2 + 2 * ((N:Int)/3) := rfl
    have := bounds 0
    omega
  have tail : ∀ i, i ≠ 0 → -(N : Int) ≤ 10 * x i ∧ 10 * x i ≤ (N : Int) := by
    intro i hi
    have mv := movement h z i
    change z i ≤ x i ∧ x i ≤ z i + _ at mv
    have b : -(N:Int) ≤ 20 * z i ∧ 20 * z i ≤ (N:Int) := by
      unfold z start
      split
      · rename_i lt
        have := bounds ⟨i.val, lt⟩
        omega
      · have aux {a : Nat} (le : a ≤ N/1000) :
            -(N:Int) ≤ 20 * (2 * (a:Int)) ∧ 20 * (2 * (a:Int)) ≤ (N:Int) := by omega
        split
        · exact aux ha
        · exact aux hd
    omega
  have norm := norm_bounds N main tail
  exact mem_universe.mpr ⟨prim, norm.1, norm.2, linear, parity, q⟩

private def encode (M N : Nat) (u v : Vector9) (w : Int) (p : Input) :
    Vector9 × Nat × Nat :=
  let z := start N u p
  (correct M w z v, (offset M w z v).toNat, (tag M (first M w z v)).toNat)

private theorem residue (hm : 0 < M) (a : Int) :
    0 ≤ a % (M:Int) ∧ (a % (M:Int)).toNat ∈ List.range M :=
  ⟨Int.emod_nonneg _ (by omega), List.mem_range.mpr (by
    have := Int.emod_lt_of_pos a (show 0 < (M : Int) by omega)
    omega)⟩

private theorem encode_inj (hm : 0 < M) (N : Nat) (u v : Vector9) (w : Int)
    (p q : Input) (eq : encode M N u v w p = encode M N u v w q) : p = q := by
  have inj {a b : Int} (e : (a % (M:Int)).toNat = (b % (M:Int)).toNat) :
      a % (M:Int) = b % (M:Int) := by
    have := (residue hm a).1
    have := (residue hm b).1
    omega
  simp only [encode, Prod.mk.injEq] at eq
  exact start_inj N u _ _ (recover (inj eq.2.1) (inj eq.2.2) eq.1)

theorem box_count (h : Chart M u v w) (hl : 1000*M ≤ N) :
    (N/1000)^9 ≤ 4 * M^2 * (Sieve.universe M N u v).length := by
  have hm : 0 < M := by have := h.positive; omega
  have count := count_injection (product (box (N/1000) 7) (pairs (N/1000)))
    (product (Sieve.universe M N u v) (product (List.range M) (List.range M)))
    (product_nodup (box_nodup _ _) (pairs_nodup _)) (encode M N u v w)
    (encode_inj hm N u v w) (fun p hp => product_mem.mpr
      ⟨member h hl hp, product_mem.mpr ⟨(residue hm _).2, (residue hm _).2⟩⟩)
  rw [product_length, product_length, product_length, box_length, List.length_range] at count
  have b := Nat.mul_le_mul (Nat.pow_le_pow_left
    (show N/1000 ≤ 2*(N/1000)+1 by omega) 7) (pairs_large (N/1000))
  rw [← Nat.pow_two, ← Nat.pow_add] at b
  apply Nat.le_trans b
  rw [Nat.pow_two M]
  exact Nat.le_trans (Nat.le_of_eq (show _ = 4 * ((2*(N/1000)+1)^7 * (pairs (N/1000)).length)
    by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left _ count) (Nat.le_of_eq (by ac_rfl)))

end PointCount.Sieve
