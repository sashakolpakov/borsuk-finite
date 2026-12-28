import PointCount.Configuration

/-!
A finite list for the height sieve in dimension nine. All tests are on
integers. The modulus, height and two congruence vectors are parameters.
The construction lists vectors in coordinate order and keeps precisely
the admissible ones. No estimate for the size of the sieve is assumed here.
-/

namespace PointCount.Sieve

open Configuration

/-- Decidable equality for use with the Boolean counting functions. -/
@[instance_reducible] def vectorEq : DecidableEq Vector9 := fun x y =>
  if h : ∀ i, x i = y i then isTrue (funext h)
  else isFalse (fun eq => h (congrFun eq))

private def gcdOn (x : Vector9) : List (Fin 9) → Nat
  | [] => 0
  | i :: is => Nat.gcd (x i).natAbs (gcdOn x is)

/-- The nonnegative greatest common divisor of all nine coordinates. -/
def content (x : Vector9) : Nat := gcdOn x (List.finRange 9)

def Primitive (x : Vector9) : Prop := content x = 1

/-- The primitive annulus with linear residue one, prescribed parity and
squared length divisible by twice the modulus. -/
def Admissible (M N : Nat) (u v x : Vector9) : Prop :=
  Primitive x ∧
  (N : Int)^2 ≤ 4 * dot x x ∧ dot x x ≤ (N : Int)^2 ∧
  (M : Int) ∣ dot x v - 1 ∧
  (∀ i, (2 : Int) ∣ x i - u i) ∧
  (2 * (M : Int)) ∣ dot x x

instance (M N : Nat) (u v x : Vector9) : Decidable (Admissible M N u v x) := by
  unfold Admissible Primitive
  infer_instance

variable {M N : Nat} {u v x y : Vector9}

theorem content_dvd (x : Vector9) (i : Fin 9) : (content x : Int) ∣ x i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  suffices ∀ is : List (Fin 9), i ∈ is → gcdOn x is ∣ (x i).natAbs from
    this _ (List.mem_finRange i)
  intro is
  induction is with
  | nil => simp
  | cons j is ih =>
    intro mem
    rw [gcdOn]
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

/-- An odd coordinate together with twice a coprime pair forces content one. -/
theorem primitive_of_coprime {x : Vector9} {a b : Nat} (h : Nat.gcd a b = 1)
    (ha : x 7 = 2 * (a : Int)) (hb : x 8 = 2 * (b : Int)) (odd : (2 : Int) ∣ x 0 - 1) :
    Primitive x := by
  have da := content_dvd x 7
  have db := content_dvd x 8
  rw [ha, ← show ((2 * a : Nat) : Int) = 2 * (a : Int) by simp] at da
  rw [hb, ← show ((2 * b : Nat) : Int) = 2 * (b : Int) by simp] at db
  have dvd := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp da) (Int.natCast_dvd_natCast.mp db)
  rw [Nat.gcd_mul_left, h, Nat.mul_one] at dvd
  have two : (content x : Int) ∣ 2 := Int.natCast_dvd_natCast.mpr dvd
  have one := Int.dvd_sub (content_dvd x 0) (Int.dvd_trans two odd)
  rw [show x 0 - (x 0 - 1) = ((1 : Nat) : Int) by omega] at one
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp one)

theorem content_scale (a : Int) (x : Vector9) :
    content (fun i => a * x i) = a.natAbs * content x := by
  unfold content
  induction List.finRange 9 with
  | nil => simp [gcdOn]
  | cons i is ih => rw [gcdOn, gcdOn, Int.natAbs_mul, ih, Nat.gcd_mul_left]

private theorem content_zero : content (fun _ => 0) = 0 := by
  unfold content
  induction List.finRange 9 with
  | nil => rfl
  | cons i is ih => simp [gcdOn, ih]

theorem nonzero (h : Admissible M N u v x) : x ≠ fun _ => 0 := by
  intro eq
  have prim := h.1
  rw [Primitive, eq, content_zero] at prim
  contradiction

/-- Primitive integer representatives of the same line differ at most by sign. -/
theorem primitive_same_line (hx : Primitive x) (hy : Primitive y) (same : SameLine x y) :
    x = y ∨ x = fun i => -y i := by
  obtain ⟨a, b, ha, _, eq⟩ := same
  have scale : a.natAbs = b.natAbs := by
    have h := congrArg content (funext eq)
    unfold Primitive at hx hy
    simpa only [content_scale, hx, hy, Nat.mul_one] using h
  rcases Int.natAbs_eq_natAbs_iff.mp scale with pos | neg
  · left
    funext i
    apply Int.eq_of_mul_eq_mul_left ha
    rw [eq, pos]
  · right
    funext i
    apply Int.eq_of_mul_eq_mul_left ha
    rw [eq, neg, Int.neg_mul_neg]

private theorem dot_neg (y v : Vector9) : dot (fun i => -y i) v = -dot y v := by
  unfold dot
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      Int.neg_mul, ih, Int.neg_add]

/-- The two linear congruences rule out the negative sign once M > 2. -/
theorem distinct (hM : 2 < M) (hx : Admissible M N u v x) (hy : Admissible M N u v y)
    (ne : x ≠ y) : ¬ SameLine x y := by
  intro same
  have neg := (primitive_same_line hx.1 hy.1 same).resolve_left ne
  have dv := Int.dvd_add hx.2.2.2.1 hy.2.2.2.1
  rw [neg, dot_neg, show -dot y v - 1 + (dot y v - 1) = -(2 : Int) by omega,
    Int.dvd_neg] at dv
  have h := Int.le_of_dvd (by decide) dv
  omega

private theorem sum_nonnegative (x : Vector9) (is : List (Fin 9)) :
    0 ≤ (is.map (fun i => x i * x i)).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    exact Int.add_nonneg (by simpa [Int.pow_succ] using Int.sq_nonneg (x i)) ih

theorem coord_square_le (x : Vector9) (i : Fin 9) : x i * x i ≤ dot x x := by
  suffices ∀ is : List (Fin 9), i ∈ is → x i * x i ≤ (is.map (fun j => x j * x j)).sum from
    this _ (List.mem_finRange i)
  intro is
  induction is with
  | nil => simp
  | cons j is ih =>
    intro mem
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · have := sum_nonnegative x is
      omega
    · have := ih h
      have nonneg : 0 ≤ x j * x j := by simpa [Int.pow_succ] using Int.sq_nonneg (x j)
      omega

theorem coord_bounds (h : Admissible M N u v x) (i : Fin 9) :
    -(N : Int) ≤ x i ∧ x i ≤ (N : Int) := by
  have le := Int.le_trans (coord_square_le x i) h.2.2.1
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at le
  constructor
  · apply Int.le_of_not_gt
    intro lt
    have sq := Int.mul_self_lt_mul_self (Int.natCast_nonneg N) (show (N : Int) < -x i by omega)
    rw [Int.neg_mul_neg] at sq
    omega
  · exact Int.le_of_not_gt (fun lt =>
      Int.not_le.mpr (Int.mul_self_lt_mul_self (Int.natCast_nonneg N) lt) le)

theorem coord_natAbs (h : Admissible M N u v x) (i : Fin 9) : (x i).natAbs ≤ N := by
  have := coord_bounds h i
  omega

/-- Integer coordinates from −N to N in ascending order. -/
def values (N : Nat) : List Int := (List.range (2 * N + 1)).map (fun i : Nat => (i : Int) - N)

theorem mem_values {a : Int} : a ∈ values N ↔ -(N : Int) ≤ a ∧ a ≤ (N : Int) := by
  rw [values, List.mem_map]
  constructor
  · rintro ⟨i, hi, eq⟩
    rw [List.mem_range] at hi
    omega
  · intro bound
    exact ⟨(a + N).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem values_nodup (N : Nat) : (values N).Nodup := by
  rw [values, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro a b ne eq
  omega

private def prepend {n : Nat} (a : Int) (x : Fin n → Int) : Fin (n+1) → Int :=
  Fin.cases a x

/-- Lexicographic enumeration of the integer box in n dimensions. -/
def box (N : Nat) : (n : Nat) → List (Fin n → Int)
  | 0 => [Fin.elim0]
  | n + 1 => (values N).flatMap (fun a => (box N n).map (prepend a))

theorem box_length (N n : Nat) : (box N n).length = (2*N+1)^n := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [box, List.length_flatMap]
    have h (l : List Int) :
        (l.map (fun a => ((box N n).map (prepend a)).length)).sum =
          l.length * (2*N+1)^n := by
      induction l with
      | nil => simp
      | cons a l hl =>
        rw [List.map_cons, List.sum_cons, List.length_map, ih, hl, List.length_cons,
          Nat.succ_mul l.length, Nat.add_comm]
    rw [h, values, List.length_map, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_box {n : Nat} {z : Fin n → Int} :
    z ∈ box N n ↔ ∀ i, -(N : Int) ≤ z i ∧ z i ≤ (N : Int) := by
  induction n with
  | zero =>
    have eq : z = Fin.elim0 := funext (fun i => i.elim0)
    exact ⟨fun _ i => i.elim0, fun _ => List.mem_singleton.mpr eq⟩
  | succ n ih =>
    rw [box, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hz⟩
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hz
      intro i
      cases i using Fin.cases with
      | zero => simpa only [prepend, Fin.cases_zero] using mem_values.mp ha
      | succ i => simpa only [prepend, Fin.cases_succ] using ih.mp ht i
    · intro hz
      refine ⟨z 0, mem_values.mpr (hz 0), List.mem_map.mpr
        ⟨fun i => z i.succ, ih.mpr (fun i => hz i.succ), ?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp [prepend]

theorem box_nodup (N n : Nat) : (box N n).Nodup := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    rw [box, List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ ih
      intro x y ne eq
      apply ne
      funext i
      simpa only [prepend, Fin.cases_succ] using congrFun eq i.succ
    · apply List.Pairwise.imp _ (values_nodup N)
      intro a b ne x hx y hy eq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
      apply ne
      simpa only [prepend, Fin.cases_zero] using congrFun eq 0

/-- The height sieve in manuscript order. All parameters are finite
integers, although the actual box is far too large to enumerate. -/
def «universe» (M N : Nat) (u v : Vector9) : List Vector9 :=
  (box N 9).filter (fun x => decide (Admissible M N u v x))

theorem mem_universe : x ∈ Sieve.universe M N u v ↔ Admissible M N u v x := by
  rw [Sieve.universe, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hx => ⟨mem_box.mpr (coord_bounds hx), hx⟩⟩

theorem universe_nodup (M N : Nat) (u v : Vector9) :
    (Sieve.universe M N u v).Nodup :=
  List.filter_sublist.nodup (box_nodup N 9)

theorem universe_nonzero (M N : Nat) (u v : Vector9) :
    ∀ x ∈ Sieve.universe M N u v, x ≠ fun _ => 0 :=
  fun _ hx => nonzero (mem_universe.mp hx)

theorem universe_distinct (hM : 2 < M) (N : Nat) (u v : Vector9) :
    ∀ x ∈ Sieve.universe M N u v, ∀ y ∈ Sieve.universe M N u v, x ≠ y → ¬SameLine x y :=
  fun _ hx _ hy => distinct hM (mem_universe.mp hx) (mem_universe.mp hy)

theorem universe_coord_bounds (M N : Nat) (u v : Vector9) :
    ∀ x ∈ Sieve.universe M N u v, ∀ i : Fin 9, -(N : Int) ≤ x i ∧ x i ≤ (N : Int) :=
  fun _ hx => coord_bounds (mem_universe.mp hx)

theorem universe_coord_natAbs (M N : Nat) (u v : Vector9) :
    ∀ x ∈ Sieve.universe M N u v, ∀ i : Fin 9, (x i).natAbs ≤ N :=
  fun _ hx => coord_natAbs (mem_universe.mp hx)

end PointCount.Sieve
