import PointCount.Sieve

/-!
A two-step correction into the congruence locus. Adjust the third
coordinate to fix the linear residue, then translate along the isotropic
vector to fix the squared norm. Keeping the two residues makes this map
injective. It moves each coordinate by less than twice the modulus.
-/

namespace PointCount.Shift
open Configuration

structure Chart (M : Nat) (u v : Vector9) (w : Int) : Prop where
  even : (2 : Int) ∣ (M : Int)
  positive : 4 ≤ M
  norm : 4 ∣ dot u u
  linear : (2 : Int) ∣ dot u v - 1
  odd : (2 : Int) ∣ u 0 - 1
  last₁ : (2 : Int) ∣ u 7
  last₂ : (2 : Int) ∣ u 8
  null : (2 * (M : Int)) ∣ dot v v
  unit : (M : Int) ∣ v 2 * w - 1
  zero₁ : v 7 = 0
  zero₂ : v 8 = 0

def add (x : Vector9) (t : Int) (y : Vector9) : Vector9 := fun i => x i + t * y i

private theorem linearity (x : Vector9) (t : Int) (y z : Vector9) :
    dot (add x t y) z = dot x z + t * dot y z := by
  unfold dot add
  induction List.finRange 9 with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

private theorem symmetry (x y : Vector9) : dot x y = dot y x := by
  simp only [dot, Int.mul_comm]

private theorem quadratic (x : Vector9) (t : Int) (y : Vector9) :
    dot (add x t y) (add x t y) = dot x x + 2 * t * dot x y + t^2 * dot y y := by
  rw [linearity, symmetry x, symmetry y, linearity, linearity, symmetry y x]
  grind

private def basis : Vector9 := fun i => if i = 2 then 1 else 0

private theorem pivot (v : Vector9) : dot basis v = v 2 := by
  rw [dot, show List.finRange 9 = [0,1,2,3,4,5,6,7,8] by decide]
  simp [basis]

def offset (M : Nat) (w : Int) (z v : Vector9) := ((1 - dot z v) * w) % (M : Int)

def first (M : Nat) (w : Int) (z v : Vector9) := add z (offset M w z v) basis

def tag (M : Nat) (x : Vector9) := (-(dot x x / 2)) % (M : Int)

def shift (M : Nat) (x v : Vector9) : Vector9 :=
  fun i => x i + (tag M x * v i) % (M : Int)

def correct (M : Nat) (w : Int) (z v : Vector9) := shift M (first M w z v) v

variable {M : Nat} {u v z x : Vector9} {w : Int}

private theorem parity_repr (par : ∀ i, (2 : Int) ∣ z i - u i) :
    z = add u 2 (fun i => (z i - u i)/2) := by
  funext i
  have := par i
  simp only [add]
  omega

private theorem first_step (h : Chart M u v w) (par : ∀ i, (2 : Int) ∣ z i - u i) :
    ((M : Int) ∣ dot (first M w z v) v - 1) ∧
    (∀ i, (2 : Int) ∣ first M w z v i - u i) := by
  unfold first
  rw [linearity, pivot]
  have e := Int.emod_add_mul_ediv ((1-dot z v)*w) M
  change offset M w z v + _ = _ at e
  constructor
  · obtain ⟨k, hk⟩ := h.unit
    refine ⟨(1 - dot z v)*k - (((1-dot z v)*w) / (M:Int))*v 2, ?_⟩
    grind
  · have p : (2 : Int) ∣ dot z v - 1 := by
      rw [parity_repr par, linearity]
      have := h.linear
      omega
    have oe : (2 : Int) ∣ offset M w z v := by
      obtain ⟨a, ha⟩ := p
      obtain ⟨b, hb⟩ := h.even
      exact ⟨-a*w - b*(((1-dot z v)*w)/(M:Int)), by grind⟩
    intro i
    unfold add
    have := Int.dvd_mul_of_dvd_left (c := basis i) oe
    have := par i
    omega

private theorem shift_repr (M : Nat) (x v : Vector9) :
    shift M x v = add (add x (tag M x) v) (M : Int)
      (fun i => -((tag M x * v i) / (M : Int))) := by
  funext i
  have := Int.emod_add_mul_ediv (tag M x * v i) M
  unfold shift add
  grind

private theorem second_step (h : Chart M u v w) (linear : (M : Int) ∣ dot x v - 1)
    (par : ∀ i, (2 : Int) ∣ x i - u i) :
    ((M : Int) ∣ dot (shift M x v) v - 1) ∧
    (∀ i, (2 : Int) ∣ shift M x v i - u i) ∧
    (2 * (M : Int)) ∣ dot (shift M x v) (shift M x v) := by
  have norm : 4 ∣ dot x x := by
    rw [parity_repr par, quadratic]
    have := h.norm
    omega
  have e := Int.emod_add_mul_ediv (-(dot x x / 2)) M
  change tag M x + _ = _ at e
  have eq : dot x x + 2 * tag M x = -2 * ((M : Int) * (-(dot x x / 2) / (M : Int))) := by
    omega
  obtain ⟨b, hb⟩ := h.even
  obtain ⟨c, hc⟩ := linear
  obtain ⟨d, hd⟩ := h.null
  let t := tag M x
  let y := fun i => -((tag M x * v i) / (M : Int))
  rw [shift_repr]
  refine ⟨?_, ?_, ?_⟩
  · rw [linearity, linearity]
    exact ⟨c + 2*t*d + dot y v, by unfold t y; grind⟩
  · have te : (2 : Int) ∣ tag M x := by
      have e' : (2 : Int) ∣ (M : Int) * (-(dot x x / 2) / (M : Int)) :=
        Int.dvd_mul_of_dvd_left h.even
      omega
    intro i
    change (2 : Int) ∣ (x i + tag M x * v i + (M : Int) * y i) - u i
    rw [show (x i + tag M x * v i + (M : Int) * y i) - u i =
      (x i - u i) + tag M x * v i + (M : Int) * y i by omega]
    exact Int.dvd_add (Int.dvd_add (par i) (Int.dvd_mul_of_dvd_left te))
      (Int.dvd_mul_of_dvd_left h.even)
  · rw [quadratic, quadratic]
    refine ⟨-(-(dot x x / 2) / (M : Int)) + t*c + t^2*d + dot (add x t v) y + b * dot y y, ?_⟩
    unfold t y
    grind

theorem corrected (h : Chart M u v w) (par : ∀ i, (2 : Int) ∣ z i - u i) :
    ((M : Int) ∣ dot (correct M w z v) v - 1) ∧
    (∀ i, (2 : Int) ∣ correct M w z v i - u i) ∧
    (2 * (M : Int)) ∣ dot (correct M w z v) (correct M w z v) :=
  second_step h (first_step h par).1 (first_step h par).2

theorem movement (h : Chart M u v w) (z : Vector9) (i : Fin 9) :
    z i ≤ correct M w z v i ∧ correct M w z v i ≤ z i + 2 * (M : Int) := by
  have hm : 0 < (M : Int) := by have := h.positive; omega
  have rem (a : Int) := And.intro (Int.emod_nonneg a (Int.ne_of_gt hm)) (Int.emod_lt_of_pos a hm)
  have o : 0 ≤ offset M w z v ∧ offset M w z v < (M : Int) := rem _
  have t := rem (tag M (first M w z v) * v i)
  have f : z i ≤ first M w z v i ∧ first M w z v i ≤ z i + (M : Int) := by
    simp only [first, add, basis]
    split <;> simp <;> omega
  unfold correct shift
  omega

theorem fixed (z : Vector9) {i : Fin 9} (hi : i ≠ 2) (hz : v i = 0) :
    correct M w z v i = z i := by
  simp [correct, shift, first, add, basis, hi, hz]

theorem recover {z' : Vector9} (a : offset M w z v = offset M w z' v)
    (b : tag M (first M w z v) = tag M (first M w z' v))
    (c : correct M w z v = correct M w z' v) : z = z' := by
  funext i
  have e := congrFun c i
  simp only [correct, shift, b] at e
  simp only [first, add, a] at e
  omega

end PointCount.Shift
