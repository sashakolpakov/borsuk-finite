module

public import FiniteBorsuk.RealPadic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting local zeros by translation

At every odd prime, two independent isotropic directions in the complement
give the factor 1 - 1/p² at *every* precision. At two, a translation
argument applies to the corrected quadratic expression in the draft.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open scoped Classical

def bit (E : Prop) : ℕ := if E then 1 else 0

theorem sum_translate {V A : Type*} [AddCommGroup V] [Fintype V] [Fintype A]
    (f : V → ℕ) (v : A → V) :
    (∑ z, ∑ t, f (z + v t)) = Fintype.card A * ∑ z, f z := by
  rw [Finset.sum_comm]
  have h (t : A) : ∑ z, f (z + v t) = ∑ z, f z := Equiv.sum_comp (Equiv.addRight (v t)) f
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem sum_zero {R : Type*} [Zero R] [Fintype R] (f : R → R)
    (hf : Function.Injective f) : ∑ t, bit (f t = 0) = 1 := by
  have h := Fintype.sum_bijective f ⟨hf, Finite.surjective_of_injective hf⟩
    (fun t => bit (f t = 0)) (fun x => bit (x = 0)) (fun _ => rfl)
  rw [h]
  simp [bit]

variable {R : Type*} [CommRing R] {n p : ℕ} {P : Plane R n}

/-- Norm square on the orthogonal complement. -/
def Q (z : P.L) : R := z.val ⬝ᵥ z.val

theorem Q_add (z x : P.L) (t : R) :
    Q (z + t • x) = Q z + 2 * (z.val ⬝ᵥ x.val) * t + Q x * t ^ 2 := by
  simp only [Q, Submodule.coe_add, Submodule.coe_smul_of_tower, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm x.val z.val]
  ring

theorem dot_shift (z x y : P.L) (t : R) :
    (z + t • x).val ⬝ᵥ y.val = z.val ⬝ᵥ y.val + t * (x.val ⬝ᵥ y.val) := by
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, add_dotProduct,
    smul_dotProduct, smul_eq_mul]

variable [Fintype R] [Fintype P.L]

theorem count_line (x : P.L) (hx : Q x = 0) (E : P.L → Prop)
    (hE : ∀ z (t : R), E (z + t • x) ↔ E z)
    (hu : ∀ z, E z → IsUnit (2 * (z.val ⬝ᵥ x.val))) :
    Fintype.card R * (∑ z, bit (E z ∧ Q z = 0)) = ∑ z, bit (E z) := by
  rw [← sum_translate (fun z => bit (E z ∧ Q z = 0)) (fun t : R => t • x)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : E z
  · simp only [hE, h, true_and, bit, ite_true]
    apply sum_zero (fun t : R => Q (z + t • x))
    intro t s hts
    simp only [Q_add, hx, zero_mul, add_zero] at hts
    exact (hu z h).mul_left_cancel (add_left_cancel hts)
  · simp [hE, h, bit]

namespace OddFrame

variable [Fact p.Prime] (A : OddFrame P) (π : R →+* ZMod p)

def residues (z : P.L) : ZMod p × ZMod p :=
  (π (z.val ⬝ᵥ A.x.val), π (z.val ⬝ᵥ A.y.val))

omit [Fintype R] in
theorem count_bad :
    (p^2) * (∑ z, bit (A.residues π z = 0)) = Fintype.card P.L := by
  choose lift hlift using ZMod.ringHom_surjective π
  let shift (t : ZMod p × ZMod p) := lift t.1 • A.a + lift t.2 • A.b
  have hs (z : P.L) (t : ZMod p × ZMod p) :
      A.residues π (z + shift t) = A.residues π z + t := by
    ext <;> simp [residues, shift, ← add_assoc, A.ax, A.ay, A.bx, A.by', hlift]
  have hc : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [← hc, ← sum_translate (fun z => bit (A.residues π z = 0)) shift]
  have he (z : P.L) : (∑ t, bit (A.residues π (z + shift t) = 0)) = 1 := by
    simp only [hs]
    exact sum_zero (fun t => A.residues π z + t) (add_right_injective _)
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

theorem count_good (hu : ∀ a, π a ≠ 0 → IsUnit a) (hp : p ≠ 2) :
    Fintype.card P.L ≤ Fintype.card R * (∑ z : P.L, bit (Q z = 0)) +
      ∑ z, bit (A.residues π z = 0) := by
  let E (z : P.L) := π (z.val ⬝ᵥ A.x.val) ≠ 0
  let F (z : P.L) := ¬ E z ∧ π (z.val ⬝ᵥ A.y.val) ≠ 0
  have htwo : IsUnit (2 : R) := hu 2 (by rw [map_ofNat]; exact two_ne hp)
  have he := count_line A.x A.xx E
    (by intros; simp [E, A.xx]) (fun _ hz => htwo.mul (hu _ hz))
  have hf := count_line A.y A.yy F
    (by intros; simp [F, E, A.yy, dotProduct_comm A.y.val A.x.val, A.xy])
    (fun _ hz => htwo.mul (hu _ hz.2))
  have partition (z : P.L) : 1 = bit (E z) + bit (F z) + bit (A.residues π z = 0) := by
    by_cases h : π (z.val ⬝ᵥ A.x.val) = 0 <;>
      by_cases h' : π (z.val ⬝ᵥ A.y.val) = 0 <;> simp [bit, E, F, h, h', residues, Prod.ext_iff]
  have hpart : Fintype.card P.L =
      (∑ z, bit (E z)) + (∑ z, bit (F z)) + ∑ z, bit (A.residues π z = 0) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      using Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => partition z)
  rw [hpart, ← he, ← hf, ← Nat.left_distrib, ← Finset.sum_add_distrib]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) _
  intro z _
  by_cases h : E z <;> by_cases hq : Q z = 0 <;> simp [bit, F, h, hq]
  split <;> decide

include A in
theorem count_zeros (hu : ∀ a, π a ≠ 0 → IsUnit a) (hp : p ≠ 2) :
    (p^2 - 1) * Fintype.card P.L ≤ p^2 * (Fintype.card R * ∑ z : P.L, bit (Q z = 0)) := by
  have h := Nat.mul_le_mul_left (p^2) (A.count_good π hu hp)
  rw [Nat.left_distrib, A.count_bad π] at h
  rw [Nat.sub_mul, Nat.one_mul]
  exact Nat.sub_le_iff_le_add.mpr h

end OddFrame

namespace TwoFrame

variable (A : TwoFrame P)

def corr (w : P.L) := A.z.val ⬝ᵥ w.val + 2 * Q w

omit [Fintype R] [Fintype P.L] in
theorem diff (w : P.L) (s t : R) :
    A.corr (w + s • A.e) - A.corr (w + t • A.e) =
    (1 + 2 * (2 * (w.val ⬝ᵥ A.e.val) + Q A.e * (s + t))) * (s - t) := by
  simp only [corr, Q_add, Submodule.coe_add, Submodule.coe_smul_of_tower, dotProduct_add,
    dotProduct_smul, smul_eq_mul, A.ze]
  ring

theorem count_corr (hu : ∀ t : R, IsUnit (1 + 2 * t)) :
    Fintype.card R * (∑ w, bit (A.corr w = 0)) = Fintype.card P.L := by
  rw [← sum_translate (fun w => bit (A.corr w = 0)) (fun t : R => t • A.e)]
  have he (w : P.L) : ∑ t : R, bit (A.corr (w + t • A.e) = 0) = 1 := by
    apply sum_zero (fun t : R => A.corr (w + t • A.e))
    intro s t h
    change A.corr (w + s • A.e) = A.corr (w + t • A.e) at h
    have he := A.diff w s t
    rw [h, sub_self] at he
    apply sub_eq_zero.mp
    exact (hu _).mul_left_cancel (he.symm.trans (mul_zero _).symm)
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

omit [Fintype R] [Fintype P.L] in
theorem Q_corr (w : P.L) : Q (A.z + (4 : R) • w) = 8 * A.corr w := by
  rw [Q_add, show Q A.z = 0 from A.zz]
  unfold corr
  ring

end TwoFrame

end FiniteBorsuk.RealTransfer
