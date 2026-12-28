module

public import FiniteBorsuk.RealChart
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Local frames for the real finite transfer

The odd-prime construction gives two more independent, mutually orthogonal
null directions in the complement. They allow the local lower bound to
be proved by translation along an isotropic line, without Gauss sums.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

variable {p n : ℕ} [Fact p.Prime]

theorem residue_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem unit_iff_residue_ne (x : ℤ_[p]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, residue_zero_iff, ← PadicInt.not_isUnit_iff, not_not]

theorem two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  change (↑(2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two]
  exact hp

theorem two_unit (hp : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  rw [unit_iff_residue_ne, map_ofNat]
  exact two_ne hp

open Polynomial in
theorem simple_root (F : Polynomial ℤ_[p]) (x : ℤ_[p])
    (hF : PadicInt.toZMod (aeval x F) = 0)
    (hF' : PadicInt.toZMod (aeval x F.derivative) ≠ 0) :
    ∃ z : ℤ_[p], aeval z F = 0 := by
  have hd := PadicInt.isUnit_iff.mp ((unit_iff_residue_ne _).mpr hF')
  have hn : ‖aeval x F‖ < ‖aeval x F.derivative‖ ^ 2 := by
    rw [hd, one_pow]
    exact (residue_zero_iff _).mp hF
  obtain ⟨z, hz, _⟩ := hensels_lemma hn
  exact ⟨z, hz⟩

open Polynomial in
theorem odd_squares (hp : p ≠ 2) : ∃ a b : ℤ_[p], a ^ 2 + b ^ 2 = -1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod p, a ≠ 0 ∧ a^2 + b^2 = -1 := by
    obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p (-1)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        simp [hx, hy] at hxy
      exact ⟨y, x, hy, by rw [add_comm, hxy]⟩
    · exact ⟨x, y, hx, hxy⟩
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective PadicInt.toZMod a
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective PadicInt.toZMod b
  let F : Polynomial ℤ_[p] := X ^ 2 + C (y^2 + 1)
  have he (t : ℤ_[p]) : aeval t F = t^2 + (y^2 + 1) := by
    simp only [F, map_add, map_pow, aeval_X, aeval_C]
    rfl
  have hF : PadicInt.toZMod (aeval x F) = 0 := by
    rw [he, map_add, map_pow, map_add, map_pow, map_one, hx, hy, ← add_assoc, hab.2, neg_add_cancel]
  have hF' : PadicInt.toZMod (aeval x F.derivative) ≠ 0 := by
    have h : aeval x F.derivative = 2 * x := by
      unfold F
      rw [derivative_add, derivative_C, derivative_X_pow]
      norm_num
    rw [h, map_mul, map_ofNat, hx]
    exact mul_ne_zero (two_ne hp) hab.1
  obtain ⟨z, hz⟩ := simple_root F x hF hF'
  rw [he, ← add_assoc] at hz
  exact ⟨z, y, eq_neg_of_add_eq_zero_left hz⟩

open Polynomial in
theorem dyadic_root : ∃ r : ℤ_[2], r^2 = -7 ∧ IsUnit (r + 2) := by
  let F : Polynomial ℤ_[2] := C 2 * X ^ 2 + X + 1
  have he (t : ℤ_[2]) : aeval t F = 2 * t^2 + t + 1 := by
    simp only [F, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one]
    rfl
  have hF : PadicInt.toZMod (aeval (-1 : ℤ_[2]) F) = 0 := by
    rw [he]
    norm_num
    rw [map_ofNat]
    decide
  have hF' : PadicInt.toZMod (aeval (-1 : ℤ_[2]) F.derivative) ≠ 0 := by
    unfold F
    rw [derivative_add, derivative_one, derivative_add, derivative_C_mul,
      derivative_X_pow, derivative_X]
    norm_num
    rw [map_ofNat]
    decide
  obtain ⟨s, hs⟩ := simple_root F (-1) hF hF'
  rw [he] at hs
  refine ⟨1 + 4 * s, ?_, ?_⟩
  · linear_combination 8 * hs
  · rw [unit_iff_residue_ne, map_add, map_add, map_mul, map_one, map_ofNat, map_ofNat,
      show (4 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide]
    simp

section Frame

variable {R : Type*} [CommRing R]

/-- A pair of null directions and dual directions, all in the complement. -/
structure OddFrame (P : Plane R n) where
  x : P.L
  y : P.L
  a : P.L
  b : P.L
  xx : x.val ⬝ᵥ x.val = 0
  yy : y.val ⬝ᵥ y.val = 0
  xy : x.val ⬝ᵥ y.val = 0
  ax : a.val ⬝ᵥ x.val = 1
  ay : a.val ⬝ᵥ y.val = 0
  bx : b.val ⬝ᵥ x.val = 0
  by' : b.val ⬝ᵥ y.val = 1

structure TwoFrame (P : Plane R n) where
  z : P.L
  e : P.L
  zz : z.val ⬝ᵥ z.val = 0
  ze : z.val ⬝ᵥ e.val = 1

def pad (k : ℕ) (v : Fin 7 → R) : Fin (7+k) → R := Fin.append v 0

theorem pad_dot (k : ℕ) (v w : Fin 7 → R) : pad k v ⬝ᵥ pad k w = v ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_add, pad, Fin.append_left, Fin.append_right]

theorem odd_frame_of_squares (hn : 7 ≤ n) (a b h : R) (hab : a^2 + b^2 = -1)
    (hh : 2 * h = 1) : ∃ P : Plane R n, Nonempty (OddFrame P) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let u := pad k ![a, b, 1, 0, 0, 0, 0]
  let d := pad k ![(0 : R), 0, 1, 0, 0, 0, 0]
  have huu : u ⬝ᵥ u = 0 := by
    simp [u, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
    linear_combination hab
  have hdu : d ⬝ᵥ u = 1 := by simp [d, u, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  have hdd : d ⬝ᵥ d = 1 := by simp [d, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  let P : Plane R (7+k) := {
    u := u, v := d - h • u, uu := huu
    vv := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_comm u d, huu, hdu, hdd, smul_eq_mul]
      linear_combination -hh
    uv := by rw [dotProduct_sub, dotProduct_smul, dotProduct_comm u d, hdu, huu, smul_zero, sub_zero] }
  have hmem (i j l m : R) : pad k ![0, 0, 0, i, j, l, m] ∈ P.L := by
    rw [Plane.mem_L]
    simp only [P, dotProduct_sub, dotProduct_smul]
    simp [u, d, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  let x : P.L := ⟨_, hmem a b 1 0⟩
  let y : P.L := ⟨_, hmem (-b) a 0 1⟩
  let v : P.L := ⟨_, hmem 0 0 1 0⟩
  let w : P.L := ⟨_, hmem 0 0 0 1⟩
  refine ⟨P, ⟨⟨x, y, v, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  all_goals simp [x, y, v, w, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  all_goals first | ring1 | linear_combination hab

theorem two_frame_of_square (hn : 7 ≤ n) (r h : R) (hr : r^2 = -7)
    (hh : (r + 2) * h = 1) : ∃ P : Plane R n, Nonempty (TwoFrame P) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let u := pad k ![r, 1, 1, 1, 2, 0, 0]
  let d := pad k ![(1 : R), 0, 0, 0, 1, 0, 0]
  let z := pad k ![0, 1, 1, -2, 0, 1, r]
  let e := pad k ![(0 : R), 0, 0, 0, 0, 1, 0]
  have huu : u ⬝ᵥ u = 0 := by
    simp [u, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
    linear_combination hr
  have hdu : d ⬝ᵥ u = r + 2 := by
    simp [u, d, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  have hdd : d ⬝ᵥ d = 2 := by
    simp [d, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
    ring
  let P : Plane R (7+k) := {
    u := u, v := h • d - (h^2) • u, uu := huu
    vv := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_comm u d, huu, hdu, hdd, smul_eq_mul]
      linear_combination -2 * h^2 * hh
    uv := by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_comm u d,
        hdu, huu, smul_zero, sub_zero, smul_eq_mul, mul_comm, hh] }
  have hz : z ∈ P.L := by
    simp only [Plane.mem_L, P, dotProduct_sub, dotProduct_smul]
    simp [u, d, z, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
    ring_nf; trivial
  have he : e ∈ P.L := by
    simp only [Plane.mem_L, P, dotProduct_sub, dotProduct_smul]
    simp [u, d, e, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
  refine ⟨P, ⟨⟨⟨z, hz⟩, ⟨e, he⟩, ?_, ?_⟩⟩⟩
  · simp [z, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]
    linear_combination hr
  · simp [z, e, pad, dotProduct, Fin.sum_univ_add, Fin.sum_univ_seven]

variable {S : Type*} [CommRing S] {P : Plane R n}

def OddFrame.map (A : OddFrame P) (f : R →+* S) : OddFrame (P.map f) where
  x := P.mapL f A.x
  y := P.mapL f A.y
  a := P.mapL f A.a
  b := P.mapL f A.b
  xx := by simp only [Plane.mapL, ← f.map_dotProduct, A.xx, map_zero]
  yy := by simp only [Plane.mapL, ← f.map_dotProduct, A.yy, map_zero]
  xy := by simp only [Plane.mapL, ← f.map_dotProduct, A.xy, map_zero]
  ax := by simp only [Plane.mapL, ← f.map_dotProduct, A.ax, map_one]
  ay := by simp only [Plane.mapL, ← f.map_dotProduct, A.ay, map_zero]
  bx := by simp only [Plane.mapL, ← f.map_dotProduct, A.bx, map_zero]
  by' := by simp only [Plane.mapL, ← f.map_dotProduct, A.by', map_one]

def TwoFrame.map (A : TwoFrame P) (f : R →+* S) : TwoFrame (P.map f) where
  z := P.mapL f A.z
  e := P.mapL f A.e
  zz := by simp only [Plane.mapL, ← f.map_dotProduct, A.zz, map_zero]
  ze := by simp only [Plane.mapL, ← f.map_dotProduct, A.ze, map_one]

end Frame

theorem exists_odd_frame (hn : 7 ≤ n) (hp : p ≠ 2) :
    ∃ P : Plane ℤ_[p] n, Nonempty (OddFrame P) := by
  obtain ⟨a, b, hab⟩ := odd_squares hp
  obtain ⟨h, hh⟩ := (two_unit hp).exists_right_inv
  exact odd_frame_of_squares hn a b h hab hh

theorem exists_two_frame (hn : 7 ≤ n) :
    ∃ P : Plane ℤ_[2] n, Nonempty (TwoFrame P) := by
  obtain ⟨r, hr, hu⟩ := dyadic_root
  obtain ⟨h, hh⟩ := hu.exists_right_inv
  exact two_frame_of_square hn r h hr hh

end FiniteBorsuk.RealTransfer
