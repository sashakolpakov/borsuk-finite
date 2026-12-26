module

public import FiniteBorsuk.RealLocal
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Positive mass near the diagonal at every precision

We use a coarser constant than the manuscript. Bounding the fibers of
multiplication by d in the n-dimensional ambient space costs at most d^n.
This is harmless as long as only finitely many d are different from one.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open scoped Classical
variable {n p j : ℕ}

theorem count_affine {R : Type*} [CommRing R] [Fintype R] [IsAddCyclic R]
    {P : Plane R n} [Fintype P.L] (a : P.L) {d : ℕ} (hd : 0 < d)
    (E F : P.L → Prop) (hf : ∀ x, E x → F (a + (d : R) • x)) :
    (∑ x, bit (E x)) ≤ d^n * ∑ x, bit (F x) := by
  let f : P.L → P.L := fun x => a + (d : R) • x
  let S := Finset.univ.filter E
  let K := (nsmulAddMonoidHom (α := R) d).ker
  have hK : Nat.card (Fin n → K) ≤ d^n := by
    rw [Nat.card_fun, Nat.card_fin, IsAddCyclic.card_nsmulAddMonoidHom_ker]
    exact Nat.pow_le_pow_left (Nat.gcd_le_right _ hd) n
  have hfiber (b : P.L) (hb : b ∈ S.image f) : (S.filter (fun x => f x = b)).card ≤ d^n := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    let T := S.filter (fun y => f y = f x)
    have ht (y : T) : (d : R) • (y.val - x) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (add_left_cancel (Finset.mem_filter.mp y.prop).2)
    let g (y : T) (i : Fin n) : K := ⟨y.val.val i - x.val i, by
      change d • (y.val.val i - x.val i) = 0
      rw [← Nat.cast_smul_eq_nsmul R]
      exact congrFun (congrArg Subtype.val (ht y)) i⟩
    have hg : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact sub_left_inj.mp (congrArg Subtype.val (congrFun huv i))
    have h := (Nat.card_le_card_of_injective g hg).trans hK
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    exact h
  have hs : S.image f ⊆ Finset.univ.filter F := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf x (Finset.mem_filter.mp hx).2⟩
  simp only [bit, Finset.sum_boole, Nat.cast_id]
  exact (S.card_le_mul_card_image _ hfiber).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hs))

variable [hp : Fact p.Prime]

def residue (hj : 0 < j) : ZMod (p^j) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hj.ne') _

theorem unit_of_residue (hj : 0 < j) (a : ZMod (p^j)) (ha : residue hj a ≠ 0) : IsUnit a := by
  rw [← ZMod.natCast_zmod_val a] at ha ⊢
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hj]
  rwa [map_natCast, Ne, CharP.cast_eq_zero_iff] at ha

/-- One choice, made over the p-adic integers before selecting a precision. -/
structure LocalPlane (p n : ℕ) [Fact p.Prime] where
  plane : Plane ℤ_[p] n
  odd : p ≠ 2 → Nonempty (OddFrame plane)
  even : p = 2 → Nonempty (TwoFrame plane)

theorem exists_local_plane (hn : 7 ≤ n) : Nonempty (LocalPlane p n) := by
  by_cases h : p = 2
  · subst p
    obtain ⟨P, hP⟩ := exists_two_frame hn
    exact ⟨⟨P, fun h => False.elim (h rfl), fun _ => hP⟩⟩
  · obtain ⟨P, hP⟩ := exists_odd_frame hn h
    exact ⟨⟨P, fun _ => hP, fun e => False.elim (h e)⟩⟩

namespace LocalPlane

variable (A : LocalPlane p n)

def reduce (j : ℕ) : Plane (ZMod (p^j)) n := A.plane.map (PadicInt.toZModPow j)

def event (j k : ℕ) (z : (A.reduce j).L) : Prop :=
  (∃ w : (A.reduce j).L, z = ((p^k : ℕ) : ZMod (p^j)) • w) ∧ 2 * Q z = 0

def count (j k : ℕ) := ∑ z, bit (A.event j k z)

theorem odd_count (hj : 0 < j) (k : ℕ) (ho : p ≠ 2) :
    (p^2 - 1) * Fintype.card (A.reduce j).L ≤
      p^2 * (p^j * ((p^k)^n * A.count j k)) := by
  obtain ⟨B⟩ := A.odd ho
  let C : OddFrame (A.reduce j) := B.map (PadicInt.toZModPow j)
  have hc := C.count_zeros (residue hj) (unit_of_residue hj) ho
  rw [ZMod.card] at hc
  refine hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  apply count_affine (P := A.reduce j) 0 (pow_pos hp.out.pos k)
    (fun z => Q z = 0) (A.event j k)
  intro z hz
  rw [zero_add]
  refine ⟨⟨z, rfl⟩, ?_⟩
  simp only [Q] at hz ⊢
  simp only [Submodule.coe_smul_of_tower, smul_dotProduct, dotProduct_smul, hz,
    smul_zero, mul_zero]

theorem even_count (hj : 0 < j) (k : ℕ) (he : p = 2) :
    Fintype.card (A.reduce j).L ≤ p^j * ((p^k * 4)^n * A.count j k) := by
  obtain ⟨B⟩ := A.even he
  let C : TwoFrame (A.reduce j) := B.map (PadicInt.toZModPow j)
  have hu (t : ZMod (p^j)) : IsUnit (1 + 2 * t) := by
    apply unit_of_residue hj
    have h2 : (2 : ZMod p) = 0 := by
      change ((2 : ℕ) : ZMod p) = 0
      rw [CharP.cast_eq_zero_iff]
      exact dvd_of_eq he
    rw [map_add, map_one, map_mul, map_ofNat, h2, zero_mul, add_zero]
    exact one_ne_zero
  have hc := C.count_corr hu
  rw [ZMod.card] at hc
  rw [← hc]
  apply Nat.mul_le_mul_left
  let r := ((p^k : ℕ) : ZMod (p^j))
  apply count_affine (P := A.reduce j) (r • C.z) (Nat.mul_pos (pow_pos hp.out.pos k) (by decide))
    (fun w => C.corr w = 0) (A.event j k)
  intro w hw
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_smul]
  change A.event j k (r • C.z + r • (4 : ZMod (p ^ j)) • w)
  rw [← smul_add]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hq := C.Q_corr w
  rw [hw, mul_zero] at hq
  unfold Q at hq ⊢
  simp only [Submodule.coe_smul_of_tower, smul_dotProduct, dotProduct_smul, hq,
    smul_zero, mul_zero]

end LocalPlane

end FiniteBorsuk.RealTransfer
