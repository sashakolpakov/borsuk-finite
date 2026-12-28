import PointCount.Configuration

/-!
Rational orthogonal projectors on the lines represented by integer vectors.
The formulas for products and traces use finite sums of rational entries.
At the zero vector the entry formula uses Lean's convention for division
by zero. All claims about lines and trace one require nonzero vectors.
-/

namespace PointCount.Projector

open Configuration

abbrev Matrix := Fin 9 → Fin 9 → Rat

def mul (A B : Matrix) : Matrix :=
  fun i j => ((List.finRange 9).map (fun k => A i k * B k j)).sum

def trace (A : Matrix) : Rat :=
  ((List.finRange 9).map (fun i => A i i)).sum

def P (x : Vector9) : Matrix :=
  fun i j => Rat.divInt (x i * x j) (dot x x)

theorem entry (x : Vector9) (i j : Fin 9) :
    P x i j = (x i : Rat) * (x j : Rat) / (dot x x : Rat) := by
  rw [P, Rat.divInt_eq_div, Rat.intCast_mul]

theorem symmetric (x : Vector9) (i j : Fin 9) : P x i j = P x j i := by
  rw [P, P, Int.mul_comm]

private theorem add_common (a b d : Int) :
    Rat.divInt a d + Rat.divInt b d = Rat.divInt (a + b) d := by
  simp only [Rat.divInt_eq_div, Rat.div_def, Rat.intCast_add, Rat.add_mul]

private theorem sum_common {α : Type} (s : List α) (a d : Int) (f : α → Int) :
    (s.map (fun i => Rat.divInt (a * f i) d)).sum =
      Rat.divInt (a * (s.map f).sum) d := by
  induction s with
  | nil => simp [Rat.zero_divInt]
  | cons i s ih =>
    rw [List.map_cons, List.sum_cons, ih, add_common, List.map_cons, List.sum_cons,
        Int.mul_add]

/-- Rank-one matrix multiplication with a common denominator. -/
theorem mul_entry (x y : Vector9) (i j : Fin 9) :
    mul (P x) (P y) i j =
      Rat.divInt (x i * y j * dot x y) (dot x x * dot y y) := by
  have h (k : Fin 9) :
      P x i k * P y k j = Rat.divInt (x i * y j * (x k * y k)) (dot x x * dot y y) := by
    rw [P, P, Rat.divInt_mul_divInt]
    congr 1
    grind
  unfold mul
  simp only [h]
  exact sum_common _ _ _ (fun k => x k * y k)

variable {x y : Vector9}

theorem idempotent (hx : x ≠ fun _ => 0) : mul (P x) (P x) = P x := by
  funext i j
  rw [mul_entry, Rat.divInt_mul_right (Int.ne_of_gt (dot_pos hx))]
  rfl

theorem trace_one (hx : x ≠ fun _ => 0) : trace (P x) = 1 := by
  have h := sum_common (List.finRange 9) 1 (dot x x) (fun i => x i * x i)
  simp only [Int.one_mul] at h
  exact h.trans (Rat.divInt_self' (Int.ne_of_gt (dot_pos hx)))

private theorem trace_product (x y : Vector9) :
    trace (mul (P x) (P y)) = Rat.divInt (dot x y ^ 2) (dot x x * dot y y) := by
  unfold trace
  simp only [mul_entry]
  simp only [Int.mul_comm _ (dot x y), Int.pow_succ, Int.pow_zero, Int.mul_one]
  exact sum_common _ _ _ (fun i => x i * y i)

/-- The trace of the product equals the squared normalized dot product. -/
theorem trace_mul (x y : Vector9) :
    trace (mul (P x) (P y)) =
      (dot x y : Rat)^2 / ((dot x x : Rat) * (dot y y : Rat)) := by
  rw [trace_product, Rat.divInt_eq_div, Rat.intCast_pow, Rat.intCast_mul]

private theorem rescale (x : Vector9) {a : Int} (ha : a ≠ 0) :
    P (fun i => a * x i) = P x := by
  have scaled : dot (fun i => a * x i) (fun i => a * x i) = (a * a) * dot x x := by
    unfold dot
    induction List.finRange 9 with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      grind
  funext i j
  rw [P, scaled, show a * x i * (a * x j) = a * a * (x i * x j) by grind,
      Rat.divInt_mul_left (show a * a ≠ 0 by simp [Int.mul_eq_zero, ha])]
  rfl

/-- Trace one for a product occurs exactly on a common rational line. -/
theorem trace_mul_one_iff (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    trace (mul (P x) (P y)) = 1 ↔ SameLine x y := by
  have h : dot x x * dot y y ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (dot_pos hx) (dot_pos hy))
  rw [trace_product, ← Rat.divInt_self' (show (1 : Int) ≠ 0 by decide),
      Rat.divInt_eq_divInt_iff h (by decide), Int.mul_one, Int.one_mul,
      ← gramGap_zero_iff hx hy, gramGap, Int.sub_eq_zero, eq_comm]

/-- Equality of the rational projector matrices tests equality of lines. -/
theorem eq_iff_sameLine (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    P x = P y ↔ SameLine x y := by
  constructor
  · intro eq
    apply (trace_mul_one_iff hx hy).mp
    rw [eq, idempotent hy, trace_one hy]
  · rintro ⟨a,b,ha,hb,scale⟩
    have eq : (fun i => a * x i) = (fun i => b * y i) := funext scale
    rw [← rescale x ha, eq, rescale y hb]

theorem trace_mul_zero_iff (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    trace (mul (P x) (P y)) = 0 ↔ dot x y = 0 := by
  have h : dot x x * dot y y ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (dot_pos hx) (dot_pos hy))
  rw [trace_product, ← Rat.zero_divInt 1, Rat.divInt_eq_divInt_iff h (by decide)]
  simp [Int.pow_succ, Int.mul_eq_zero]

/-- The usual matrix action on rational column vectors. -/
def act (A : Matrix) (z : Fin 9 → Rat) : Fin 9 → Rat :=
  fun i => ((List.finRange 9).map (fun j => A i j * z j)).sum

private theorem scaled_sum (s : List (Fin 9)) (f g : Fin 9 → Rat) (a : Rat)
    (h : ∀ j, f j = a * g j) : (s.map f).sum = a * (s.map g).sum := by
  induction s with
  | nil => simp
  | cons j s ih =>
    rw [List.map_cons, List.sum_cons, h, ih, List.map_cons, List.sum_cons, Rat.mul_add]

/-- Every rational multiple of the representative is fixed. -/
theorem fixes (hx : x ≠ fun _ => 0) (c : Rat) :
    act (P x) (fun j => c * x j) = fun i => c * x i := by
  funext i
  have h (j : Fin 9) : P x i j * (c * x j) = (c * x i) * P x j j := by
    rw [entry, entry, Rat.div_def, Rat.div_def]
    grind
  have e : act (P x) (fun j => c * x j) i = (c * x i) * trace (P x) :=
    scaled_sum _ _ _ _ h
  rw [e, trace_one hx, Rat.mul_one]

/-- The image is precisely the one-dimensional rational subspace spanned by x. -/
theorem image_iff (hx : x ≠ fun _ => 0) (z : Fin 9 → Rat) :
    (∃ w, act (P x) w = z) ↔ ∃ c : Rat, z = fun i => c * x i := by
  constructor
  · rintro ⟨w,rfl⟩
    let f : Fin 9 → Rat := fun j => (x j : Rat) * w j / (dot x x : Rat)
    refine ⟨((List.finRange 9).map f).sum,?_⟩
    funext i
    rw [Rat.mul_comm]
    exact scaled_sum _ _ f _ (fun j => by
      unfold f
      rw [entry, Rat.div_def, Rat.div_def]
      grind)
  · rintro ⟨c,rfl⟩
    exact ⟨_,fixes hx c⟩

end PointCount.Projector
