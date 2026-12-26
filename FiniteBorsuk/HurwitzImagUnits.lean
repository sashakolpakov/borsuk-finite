module

public import FiniteBorsuk.HurwitzImag

/-!
# Unit factors and congruent endpoints for the quaternionic incidence kernel

The unit condition only costs the size of a single residue group. The
remaining restrictions already force agreement of the two imaginary
coordinates and hence of the chart points at the requested precision.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart

open FiniteBorsuk.RealTransfer (bit)
open scoped Quaternion Classical

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

/-- Applying a scalar reduction to all four quaternionic coordinates. -/
def quatMap (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [sub_eq_add_neg]

theorem quatMap_star (f : R →+* S) (x : ℍ[R]) :
    quatMap f (star x) = star (quatMap f x) := by
  ext <;> simp [quatMap]

theorem quatMap_smul (f : R →+* S) (d : R) (x : ℍ[R]) :
    quatMap f (d • x) = (f d) • quatMap f x := by
  ext <;> simp [quatMap]

theorem quatMap_form (f : R →+* S) (x y : ι → ℍ[R]) :
    quatMap f (form x y) = form (quatMap f ∘ x) (quatMap f ∘ y) := by
  simp only [form, map_sum, map_mul, quatMap_star, Function.comp_apply]

theorem quatMap_Y (f : R →+* S) (u v z : ι → ℍ[R]) (t r : ℍ[R]) :
    quatMap f ∘ Y u v z t r =
      Y (quatMap f ∘ u) (quatMap f ∘ v) (quatMap f ∘ z) (quatMap f t) (quatMap f r) := by
  funext i
  simp only [Function.comp_apply, Y, X, Pi.add_apply, scale, map_mul, map_sub, map_add,
    map_ofNat, quatMap_form]

theorem quatMap_congr (f : R →+* S) {d : R} (hd : f d = 0)
    {x y a : ℍ[R]} (hxy : x - y = d • a) :
    quatMap f x = quatMap f y := by
  rw [← sub_eq_zero, ← map_sub, hxy, quatMap_smul, hd, zero_smul]

namespace Local

variable {u v : ι → ℍ[R]}

/-- An ordered parameter triple. The first factor is a unit, the
second the middle vector, and the last an imaginary quaternion. -/
abbrev Params (u v : ι → ℍ[R]) := ℍ[R]ˣ × middle u v × Imag R

def point (x : Params u v) : ι → ℍ[R] := Y u v x.2.1.val x.2.2.1 x.1.val

/-- Restrict the kernel to a difference divisible by d and units
agreeing after reduction. In the application, d = p^k. -/
def Near (f : R →+* S) (d : R) (x y : Params u v) : Prop :=
  quatMap f x.1.val = quatMap f y.1.val ∧
  (∃ a : middle u v, x.2.1 - y.2.1 = d • a) ∧ form (point x) (point y) = 0

/-- The imaginary congruence requires no additional restriction. -/
theorem Near.imag {f : R →+* S} {d : R} {x y : Params u v} (h : Near f d x y)
    (huv : Hyperbolic u v) (hd : f d = 0) :
    quatMap f y.2.2.1 = quatMap f x.2.2.1 := by
  obtain ⟨a, ha⟩ := h.2.1
  have he : x.2.1.val - y.2.1.val = d • a.val := congrArg Subtype.val ha
  obtain ⟨c,hc⟩ := imag_congr huv x.2.1.property y.2.1.property
    x.1.isUnit y.1.isUnit x.2.2 y.2.2 h.2.2 he
  exact quatMap_congr f hd hc

theorem Near.congr {f : R →+* S} {d : R} {x y : Params u v} (h : Near f d x y)
    (huv : Hyperbolic u v) (hd : f d = 0) :
    quatMap f ∘ point x = quatMap f ∘ point y := by
  obtain ⟨a, ha⟩ := h.2.1
  have he : x.2.1.val - y.2.1.val = d • a.val := congrArg Subtype.val ha
  have hh : quatMap f ∘ x.2.1.val = quatMap f ∘ y.2.1.val :=
    funext fun i => quatMap_congr f hd (a := a.val i) (congrFun he i)
  rw [point, point, quatMap_Y, quatMap_Y, hh, h.1, h.imag huv hd]

section Units

variable [Fintype ℍ[R]ˣ]

def unitCount (f : R →+* S) : ℕ := ∑ s : ℍ[R]ˣ, bit (quatMap f s.val = 1)

theorem unit_count_row (f : R →+* S) (r : ℍ[R]ˣ) :
    (∑ s : ℍ[R]ˣ, bit (quatMap f r.val = quatMap f s.val)) = unitCount f := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft r) _ _ ?_
  intro s
  change bit (quatMap f s.val = 1) = bit (quatMap f r.val = quatMap f (r*s).val)
  rw [Units.val_mul, map_mul]
  have h : quatMap f r.val = quatMap f r.val * quatMap f s.val ↔ quatMap f s.val = 1 := by
    constructor
    · intro he
      apply (r.isUnit.map (quatMap f)).mul_left_cancel
      rw [mul_one, ← he]
    · intro he
      rw [he, mul_one]
  simp only [h]

theorem unit_count_col (f : R →+* S) (s : ℍ[R]ˣ) :
    (∑ r : ℍ[R]ˣ, bit (quatMap f r.val = quatMap f s.val)) = unitCount f := by
  simpa only [eq_comm] using unit_count_row f s

/-- Even without surjectivity of reduction on units, the size of every
nonempty fiber is at least the total number of units divided by |S|⁴. -/
theorem unit_count_lower [Fintype S] (f : R →+* S) :
    Fintype.card ℍ[R]ˣ ≤ Fintype.card S ^ 4 * unitCount f := by
  let : Fintype ℍ[S] := Fintype.ofEquiv _ (Quaternion.equivTuple S).symm
  have hcard : Fintype.card ℍ[S] = Fintype.card S ^ 4 := by
    rw [Fintype.card_congr (Quaternion.equivTuple S), Fintype.card_fun, Fintype.card_fin]
  have hb (a : ℍ[S]) : (∑ r : ℍ[R]ˣ, bit (quatMap f r.val = a)) ≤ unitCount f := by
    by_cases he : ∃ s : ℍ[R]ˣ, quatMap f s.val = a
    · obtain ⟨s,rfl⟩ := he
      exact (unit_count_col f s).le
    · push Not at he
      simp [bit,he]
  calc
    _ = ∑ r : ℍ[R]ˣ, ∑ a : ℍ[S], bit (quatMap f r.val = a) := by simp [bit]
    _ ≤ _ := by
      rw [Finset.sum_comm, ← hcard, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun a _ => hb a)

end Units

variable [Fintype R] [Fintype (middle u v)] [Fintype ℍ[R]ˣ]

/-- Count in the two-parameter kernel, including the unit factor. -/
def nearCount (f : R →+* S) (d : R) (u v : ι → ℍ[R]) [Fintype (middle u v)] : ℕ :=
  unitCount f * ∑ a : middle u v, bit ((∃ c : middle u v, a = d • c) ∧ 2 * normForm a = 0)

theorem near_count_row (h : Hyperbolic u v) (f : R →+* S) (d : R) (x : Params u v) :
    (∑ y : Params u v, bit (Near f d x y)) = nearCount f d u v := by
  obtain ⟨r,z,t⟩ := x
  rw [nearCount, ← unit_count_row f r, Finset.sum_mul]
  unfold Params
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Fintype.sum_prod_type]
  by_cases hs : quatMap f r.val = quatMap f s.val
  · rw [show bit (quatMap f r.val = quatMap f s.val) = 1 by simp [bit, hs], one_mul]
    simp only [Near, point, hs, true_and]
    exact sum_Y_row h r.isUnit s.isUnit d z t
  · simp [Near, bit, hs]

theorem near_count_col (h : Hyperbolic u v) (f : R →+* S) (d : R) (y : Params u v) :
    (∑ x : Params u v, bit (Near f d x y)) = nearCount f d u v := by
  obtain ⟨s,w,b⟩ := y
  rw [nearCount, ← unit_count_col f s, Finset.sum_mul]
  unfold Params
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Fintype.sum_prod_type]
  by_cases hr : quatMap f r.val = quatMap f s.val
  · rw [show bit (quatMap f r.val = quatMap f s.val) = 1 by simp [bit, hr], one_mul]
    simp only [Near, point, hr, true_and]
    exact sum_Y_col h r.isUnit s.isUnit d w b
  · simp [Near, bit, hr]

end Local

end FiniteBorsuk.Hurwitz.Chart
