module

public import FiniteBorsuk.HurwitzCharacter

/-!
# Projected density losses in the finite operator

Compress equal columns and identical rows before applying Parseval.
The column projection here is the character of the row image. Its
fibers can include many integer residues, since the grid modulus is
much larger than the order of the phase.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical ComplexConjugate

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete

section Compression
variable {R I : Type*} [AddCommGroup R] [Fintype R] [Fintype I]

/-- Parseval with the characters as the coefficient indices. -/
lemma dual_parseval (v : AddChar R ℂ → ℂ) :
    (∑ y : R, ‖∑ ψ, v ψ * ψ y‖^2) = (Fintype.card R:ℝ) * ∑ ψ, ‖v ψ‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_comm]
  have h (φ : AddChar R ℂ) (y : R) :
      v ψ * ψ y * conj (v φ * φ y) = (v ψ * conj (v φ)) * (ψ - φ) y := by
    rw [map_mul,AddChar.sub_apply,AddChar.map_neg_eq_conj]
    ring
  simp_rw [h,← mul_sum,AddChar.sum_eq_ite,sub_eq_zero]
  simp [mul_comm]

def FiberBound {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (C : ℝ) : Prop :=
  ∀ y, (Fintype.card Y : ℝ) * (univ.filter fun x => f x = y).card ≤ C * Fintype.card X

lemma FiberBound.test {X Y : Type*} [Fintype X] [Fintype Y] {C : ℝ}
    {f : X → Y} (hf : FiberBound f C) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (Fintype.card Y : ℝ) * (∑ x, g (f x)) ≤ C * Fintype.card X * ∑ y, g y := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun _ _ => mem_univ _),mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have he : (∑ x with f x = y, g (f x)) = (∑ x with f x = y, g y) :=
    sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (hg y)

lemma FiberBound.compress {X Y : Type*} [Fintype X] [Fintype Y] {C : ℝ}
    {f : X → Y} (hf : FiberBound f C) (u : X → ℂ) :
    (Fintype.card Y : ℝ) * (∑ y, ‖∑ x with f x = y, u x‖^2) ≤
      C * Fintype.card X * ∑ x, ‖u x‖^2 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun _ _ => mem_univ _) (fun x => ‖u x‖^2),mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  let S := univ.filter fun x => f x = y
  have hs : ‖∑ x ∈ S, u x‖^2 ≤ (S.card:ℝ) * ∑ x ∈ S, ‖u x‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖u x‖)
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf y) (by positivity)

theorem compressed_operator {r : I → R} {c : I → AddChar R ℂ} {B D : ℝ}
    (hb : 0 ≤ B) (hr : FiberBound r B) (hc : FiberBound c D) (u : I → ℂ) :
    (Fintype.card R : ℝ) * (∑ x, ‖∑ y, u y * c y (r x)‖ ^ 2) ≤
      B * D * (Fintype.card I : ℝ)^2 * ∑ y, ‖u y‖ ^ 2 := by
  let v (ψ : AddChar R ℂ) := ∑ y with c y = ψ, u y
  have he (z : R) : (∑ y, u y * c y z) = ∑ ψ, v ψ * ψ z := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c)
      (fun _ _ => mem_univ _) (fun y => u y * c y z)]
    refine sum_congr rfl fun ψ _ => ?_
    rw [show v ψ = _ from rfl,sum_mul]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  have h := hr.test (fun z => ‖∑ y, u y * c y z‖^2) (fun _ => sq_nonneg _)
  apply h.trans
  simp_rw [he]
  rw [dual_parseval]
  have h' := hc.compress u
  rw [AddChar.card_eq] at h'
  exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ B * Fintype.card I)).trans_eq
    (by ring)

end Compression

section Characters

variable {G : Type*} [AddCommGroup G]

def rowMap (T : Finset G) (χ : G →+ AddChar G ℂ) (x : ↥T) : χ.range :=
  χ.rangeRestrict x.val

def columnMap (T : Finset G) (χ : G →+ AddChar G ℂ) (x : ↥T) :
    AddChar χ.range ℂ :=
  (AddChar.doubleDualEmb x.val).compAddMonoidHom χ.range.subtype

theorem column_apply (T : Finset G) (χ : G →+ AddChar G ℂ) (x y : ↥T) :
    columnMap T χ y (rowMap T χ x) = χ x.val y.val := rfl

end Characters

variable {s : ℕ} {i : Frequency} {K P Q : ℝ}

structure Counts (T : Finset (Digits s)) (h : precision i ≤ s) (K P Q : ℝ) : Prop where
  image : (‖frequencies.a i‖^10)^2 ≤ K * Fintype.card (digitCharacter h).range
  row : FiberBound (rowMap T (digitCharacter h))
    (P * 3^(frequencies.q i).primeFactors.card * (frequencies.c i:ℝ)^2)
  column : FiberBound (columnMap T (digitCharacter h))
    (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i)

theorem Counts.finite {T : Finset (Digits s)} {h : precision i ≤ s}
    (hc : Counts T h K P Q) (hk : 0 ≤ K) (hp : 0 ≤ P) :
    FiniteBound T i (K*P*Q) := by
  intro u
  have hd := frequencies.nonzero i
  have ht := compressed_operator (by positivity) hc.row hc.column u
  simp only [column_apply,character_apply] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (‖frequencies.a i‖^10)^2 by positivity)
  apply (mul_le_mul_of_nonneg_right hc.image (by positivity)).trans
  rw [mul_assoc K]
  apply (mul_le_mul_of_nonneg_left ht hk).trans_eq
  rw [Family.major,div_pow,mul_pow,mul_pow (3 ^ _ : ℝ),Real.sq_sqrt (by positivity)]
  norm_num
  field_simp

namespace Cylinders

variable (A : Cylinders)

def UniformCounts (K P Q : ℝ) : Prop :=
  ∀ j i, Counts (A.allowed j (max j (precision i))) (le_max_right j (precision i)) K P Q

theorem uniform_of_counts (hk : 0 ≤ K) (hp : 0 ≤ P) (hc : A.UniformCounts K P Q) :
    A.UniformBound (K*P*Q) :=
  fun j i => (hc j i).finite hk hp

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
