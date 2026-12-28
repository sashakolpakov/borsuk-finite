import Std

/-!
Rational projector coordinates with integer numerators and denominator 6 Q(x).
The input vectors may have arbitrary integer entries. The polynomial identities
also hold at zero, where the rational map itself is undefined.
-/

namespace Geometry

abbrev Vector9 := Fin 9 → Int
abbrev Position := Fin 9 × Fin 9
abbrev Label := Fin 9 ⊕ (Position × Position × Int)

def indices := List.finRange 9
def tailIndices := (List.finRange 8).map Fin.succ

/-- Strict upper triangle in row order. -/
def upper : List (Fin 9) → List Position
  | [] => []
  | i :: s => s.map (fun j => (i, j)) ++ upper s

/-- Consecutive pairs, each used once for a sum and once for a difference. -/
def paired : List Position → List (Position × Position × Int)
  | a :: b :: s => (a, b, 1) :: (a, b, -1) :: paired s
  | _ => []

def labels : List Label :=
  tailIndices.map Sum.inl ++ (paired (upper indices)).map Sum.inr

theorem dimension : labels.length = 44 ∧ labels.Nodup := by decide

def total {α : Type} (s : List α) (f : α → Int) : Int := (s.map f).sum

def inner (s : List (Fin 9)) (x y : Vector9) := total s (fun i => x i * y i)
def dot := inner indices
def Q (x : Vector9) := dot x x

/-- On a trace-zero diagonal d the reflection retains d_i + d_0 / 2 for i > 0. -/
def numerator (x : Vector9) : Label → Int
  | .inl i => 6 * x i ^ 2 + 3 * x 0 ^ 2 - Q x
  | .inr (a, b, sign) => 6 * (x a.1 * x a.2 + sign * (x b.1 * x b.2))

private theorem total_cons {α : Type} (a : α) (s : List α) (f : α → Int) :
    total (a :: s) f = f a + total s f := by simp [total]

private theorem total_join {α β γ : Type} (s : List α) (t : List β) (p : α → γ)
    (f : γ → Int) (u : β → γ) :
    total (s.map p ++ t.map u) f = total s (fun i => f (p i)) + total t (fun j => f (u j)) := by
  simp [total, List.sum_append, Function.comp_def]

private theorem rows (s : List (Fin 9)) (x y : Vector9) (a b : Int) :
    total s (fun j => (a * x j - b * y j) ^ 2) =
      a ^ 2 * inner s x x + b ^ 2 * inner s y y - 2 * a * b * inner s x y := by
  unfold inner
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total_cons]
    grind

def entry (x y : Vector9) (a b : Int) (p : Position) :=
  a * x p.1 * x p.2 - b * y p.1 * y p.2

private theorem triangle (s : List (Fin 9)) (x y : Vector9) (a b : Int) :
    total s (fun i => (entry x y a b (i, i)) ^ 2) +
      2 * total (upper s) (fun p => (entry x y a b p) ^ 2) =
    a ^ 2 * (inner s x x) ^ 2 + b ^ 2 * (inner s y y) ^ 2 -
      2 * a * b * (inner s x y) ^ 2 := by
  induction s with
  | nil => simp [inner, total, upper]
  | cons i s ih =>
    have r := rows s x y (a * x i) (b * y i)
    simp only [inner, total, entry, upper, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def] at ih r ⊢
    grind

private theorem trace (s : List (Fin 9)) (x y : Vector9) (a b : Int) :
    total s (fun i => entry x y a b (i, i)) = a * inner s x x - b * inner s y y := by
  unfold inner entry
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total_cons]
    grind

private theorem shift (s : List (Fin 9)) (d : Vector9) :
    total s (fun i => (6 * d i + 3 * d 0) ^ 2) =
      36 * total s (fun i => d i ^ 2) + 36 * d 0 * total s d +
      9 * (s.length : Int) * d 0 ^ 2 := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem diagonal_identity (d : Vector9) (traceless : total indices d = 0) :
    total tailIndices (fun i => (6 * d i + 3 * d 0) ^ 2) =
      36 * total indices (fun i => d i ^ 2) := by
  have ind : indices = 0 :: tailIndices := List.finRange_succ
  have len : tailIndices.length = 8 := by decide
  rw [ind, total_cons] at traceless
  rw [shift, len, ind, total_cons]
  grind

private theorem pairing (s : List Position) (f : Position → Int) (even : s.length % 2 = 0) :
    total (paired s) (fun p => (6 * (f p.1 + p.2.2 * f p.2.1)) ^ 2) =
      72 * total s (fun a => (f a) ^ 2) := by
  induction s using paired.induct with
  | case1 a b s ih =>
    simp only [List.length_cons] at even
    have smaller := ih (by omega)
    simp only [paired, total_cons]
    grind
  | case2 s h =>
    cases s with
    | nil => simp [total, paired]
    | cons a s =>
      cases s with
      | nil => simp at even
      | cons b t => exact False.elim (h a b t rfl)

/-- Multiplying the squared coordinate distance by (6 Q(x) Q(y))^2 gives
72 Q(x) Q(y) times the Gram determinant, including for proportional inputs. -/
theorem distance_identity (x y : Vector9) :
    total labels (fun l => (Q y * numerator x l - Q x * numerator y l) ^ 2) =
      72 * Q x * Q y * (Q x * Q y - dot x y ^ 2) := by
  let f := entry x y (Q y) (Q x)
  let d : Vector9 := fun i => f (i, i)
  have zero : total indices d = 0 := by
    have h := trace indices x y (Q y) (Q x)
    change total indices d = Q y * Q x - Q x * Q y at h
    rw [h, Int.mul_comm, Int.sub_self]
  have diag : (fun i => (Q y * numerator x (.inl i) - Q x * numerator y (.inl i)) ^ 2) =
      (fun i => (6 * d i + 3 * d 0) ^ 2) := by
    funext i
    simp only [numerator, d, f, entry]
    grind
  have off : (fun p => (Q y * numerator x (.inr p) - Q x * numerator y (.inr p)) ^ 2) =
      (fun p => (6 * (f p.1 + p.2.2 * f p.2.1)) ^ 2) := by
    funext p
    rcases p with ⟨a, b, sign⟩
    simp only [numerator, f, entry]
    grind
  have tr := triangle indices x y (Q y) (Q x)
  change total indices (fun i => d i ^ 2) + 2 * total (upper indices) (fun p => f p ^ 2) =
    Q y ^ 2 * Q x ^ 2 + Q x ^ 2 * Q y ^ 2 - 2 * Q y * Q x * dot x y ^ 2 at tr
  rw [labels, total_join, diag, off, diagonal_identity d zero, pairing _ f (by decide)]
  grind

/-- For positive squared lengths the rational squared distance is at most two.
It equals two precisely on perpendicular pairs. -/
theorem diameter_bound (x y : Vector9) (hx : 0 < Q x) (hy : 0 < Q y) :
    let D := total labels (fun l => (Q y * numerator x l - Q x * numerator y l) ^ 2)
    D ≤ 2 * (6 * Q x * Q y) ^ 2 ∧ (D = 2 * (6 * Q x * Q y) ^ 2 ↔ dot x y = 0) := by
  dsimp only
  rw [distance_identity]
  have pos : 0 < 72 * Q x * Q y := Int.mul_pos (Int.mul_pos (by decide) hx) hy
  have bound := Int.mul_nonneg (Int.le_of_lt pos) (Int.sq_nonneg (dot x y))
  refine ⟨by grind, ?_⟩
  constructor
  · intro eq
    have zero : 72 * Q x * Q y * dot x y ^ 2 = 0 := by grind
    simp [Int.mul_eq_zero, Int.ne_of_gt pos, Int.pow_succ] at zero
    grind
  · intro h
    grind

end Geometry
