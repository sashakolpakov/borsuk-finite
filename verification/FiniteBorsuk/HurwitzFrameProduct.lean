module

public import FiniteBorsuk.HurwitzOrderImage

/-!
# Factoring the full image size

The local coordinates of a finite frame can be chosen independently.
Each projected local point at exponent vₚ(q) therefore contributes a
factor to the size of the full image.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice
attribute [local instance] primeFact residueTopology residueDiscrete

variable (A : System) {i : Frequency}

def localImage (p : Factors i) := univ.image ((A (factorPrime p).val).read (exponent p))

theorem lower_onto (i : Frequency) :
    Function.Surjective (fun x : A.Frame i => fun p : Factors i => A.lower p x) := by
  intro y
  choose a ha using fun p : Factors i =>
    (A (factorPrime p).val).proj_surjective (exponent p) (y p)
  let v (r : Nat.Primes) : (A r).compatible :=
    if h : r.val ∈ (precision i).primeFactors then a ⟨r.val,h⟩ else 1
  refine ⟨A.projection (primesThrough (precision i)) (precision i) v,?_⟩
  funext p
  have hv : v (factorPrime p).val = a p := by
    dsimp only [v]
    exact dite_eq_left p.prop
  change (A (factorPrime p).val).trunc (exponent_le p)
    ((v (factorPrime p).val).val (precision i)) = y p
  rw [hv,(a p).prop]
  exact ha p

theorem orderImage_lower (i : Frequency) :
    (∏ p : Factors i, (A.localImage p).card) ≤ (univ.image (A.orderPoint i)).card := by
  let B := ∀ p : Factors i, ↥(A.localImage p)
  have hb (z : B) : ∃ x : A.Frame i, ∀ p : Factors i,
      (A (factorPrime p).val).read (exponent p) (A.lower p x) = (z p).val := by
    choose y _ hy using fun p : Factors i => mem_image.mp (z p).prop
    obtain ⟨x,hx⟩ := A.lower_onto i y
    exact ⟨x,fun p => (congrArg ((A (factorPrime p).val).read (exponent p)) (congrFun hx p)).trans
      (hy p)⟩
  choose f hf using hb
  let g (z : B) : ↥(univ.image (A.orderPoint i)) := ⟨_,mem_image_of_mem _ (mem_univ (f z))⟩
  have hi : Function.Injective g := by
    intro x y hxy
    funext p
    apply Subtype.ext
    rw [← hf x p,← hf y p]
    funext k
    rw [← A.read_order,← A.read_order]
    exact congrArg (fun z : Residue i => ZMod.equivPi (precision i) i.finite.ne' (z k) p)
      (congrArg Subtype.val hxy)
  have hh := Fintype.card_le_of_injective g hi
  simpa only [B,Fintype.card_pi,Fintype.card_coe] using hh

lemma order_product (i : Frequency) :
    ∏ p : Factors i, p.val ^ exponent p = precision i :=
  (Nat.prod_primeFactors_coe_pow_factorization (show precision i ≠ 0 from i.finite.ne')).symm

def LocalSizes (Q : ℝ) : Prop :=
  ∀ (i : Frequency) (p : Factors i),
    ((p.val : ℝ)^exponent p)^20 ≤
      (if p.val = 2 then Q else 1) * 3 * ((p.val:ℝ)^exponent p) * (A.localImage p).card

theorem fullSize_of_local {Q : ℝ} (hq : 1 ≤ Q) (hl : A.LocalSizes Q) : A.FullSize Q := by
  intro i
  have he : frequencies.q i = precision i := congrArg addOrderOf (frequencies_residue i)
  have hp : (∏ p : Factors i, (p.val : ℝ)^exponent p) = precision i := by
    exact_mod_cast order_product i
  have hi : (∏ p : Factors i, ((A.localImage p).card:ℝ)) ≤ (univ.image (A.orderPoint i)).card := by
    exact_mod_cast A.orderImage_lower i
  have hq' : (∏ p : Factors i, if p.val = 2 then Q else 1) ≤ Q := by
    rw [Finset.prod_coe_sort (precision i).primeFactors (fun p => if p = 2 then Q else (1:ℝ))]
    rw [prod_ite_eq' _ _ (fun _ => Q)]
    split
    · exact le_rfl
    · exact hq
  have h := prod_le_prod₀ (s := univ) (fun p _ => by positivity) (fun p _ => hl i p)
  rw [prod_pow,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_coe,hp] at h
  have hc : Fintype.card (Residue i) = (precision i)^20 := by
    rw [Fintype.card_fun,ZMod.card,show Fintype.card Axis = 20 by decide]
  rw [hc,Nat.cast_pow,he]
  apply h.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq' (by positivity)) (by positivity)) hi
    (by positivity) (by
      have : 0 ≤ Q := by linarith
      positivity)

end FiniteBorsuk.Hurwitz.Chart.Local.System
