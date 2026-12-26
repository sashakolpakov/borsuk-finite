module

public import FiniteBorsuk.HurwitzFrameProduct
public import FiniteBorsuk.HurwitzMask
public import FiniteBorsuk.HurwitzUnitSize
public import FiniteBorsuk.HurwitzDoubling

/-!
# The full density loss for every order-five chart

The complement has at least twelve scalar parameters. The fiber of
the chart determines the quaternionic unit, the imaginary parameter
and the doubled middle vector. Only the prime two can contribute
multiplicity to that last datum.
-/

@[expose] public noncomputable section
open Finset
open scoped Classical Quaternion

namespace FiniteBorsuk.Hurwitz.Chart.Local

attribute [local instance] primeFact residues

section Middle

variable {R : Type*} [CommRing R] [Fintype R] [Fintype ℍ[R]]
    {u v : Fin 5 → ℍ[R]} [Fintype (middle u v)]

theorem middle_size (h : Hyperbolic u v) :
    Fintype.card R ^ 12 ≤ Fintype.card (middle u v) := by
  let f (x : middle u v × ℍ[R] × ℍ[R]) :=
    x.1.val + scale u x.2.1 + scale v x.2.2
  have hf : Function.Surjective f := by
    intro y
    let a := form v y
    let b := form u y
    let z := y - scale v b - scale u a
    have hz : z ∈ middle u v := by
      constructor <;> simp [z,form_sub_right,form_scale_right,h.uu,h.vu,h.uv,h.vv,a,b]
    exact ⟨(⟨z,hz⟩,a,b),by simp [f,z]⟩
  have hc := Fintype.card_le_of_surjective f hf
  have hq : Fintype.card ℍ[R] = Fintype.card R ^ 4 := by
    rw [Fintype.card_congr (Quaternion.equivTuple R),Fintype.card_fun,Fintype.card_fin]
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_prod,hq] at hc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (Fintype.card R ^ 4 * Fintype.card R ^ 4)
    by positivity)
  exact le_trans (le_of_eq (by ring)) hc

end Middle

namespace IntegralFrame

variable {p j : ℕ} [Fact p.Prime] (A : IntegralFrame p)

theorem fiber_size
    (hu : ((p^j : ℕ):ℝ)^4 ≤ 3 * (Fintype.card (ℍ[ZMod (p^j)])ˣ : ℝ)) :
    ((p^j : ℕ):ℝ)^20 ≤ 3 * ((p^j : ℕ):ℝ) * Fintype.card (A.Fiber j) := by
  have hm := middle_size (A.hyp j)
  rw [ZMod.card] at hm
  have hm' : ((p^j : ℕ):ℝ)^12 ≤
      (Fintype.card (middle (reduced j A.u) (reduced j A.v)) : ℝ) := by exact_mod_cast hm
  have he : Fintype.card (A.Fiber j) = Fintype.card (A.Triple j) :=
    Fintype.card_congr Heis.equiv
  rw [he]
  unfold Triple Params
  rw [Fintype.card_prod,Fintype.card_prod,Imag.card,ZMod.card]
  push_cast at hu hm' ⊢
  have hl := mul_le_mul hu hm' (by positivity) (by positivity)
  calc
    _ = ((p:ℝ)^j)^4 * ((p:ℝ)^j)^12 * ((p:ℝ)^j)^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hl (show 0 ≤ ((p:ℝ)^j)^4 by positivity)).trans_eq
      (by ring)

theorem read_fiber (x : A.Fiber j) :
    (univ.filter (fun y : A.Fiber j => A.read j y = A.read j x)).card ≤
      (univ.filter (fun w : Fin 5 → ℍ[ZMod (p^j)] => w+w = x.z.val+x.z.val)).card := by
  let S := univ.filter (fun y : A.Fiber j => A.read j y = A.read j x)
  let T := univ.filter (fun w : Fin 5 → ℍ[ZMod (p^j)] => w+w = x.z.val+x.z.val)
  have he (y : ↥S) :
      y.val.r = x.r ∧ y.val.z.val + y.val.z.val = x.z.val + x.z.val ∧ y.val.t = x.t := by
    apply (Heis.point_eq_iff (A.hyp j) y.val x).mp
    funext i
    apply (Quaternion.equivTuple _).injective
    funext k
    exact congrFun (mem_filter.mp y.prop).2 (i,k)
  let f (y : ↥S) : ↥T := ⟨y.val.z.val,mem_filter.mpr ⟨mem_univ _,(he y).2.1⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have hz : a.val.z.val = b.val.z.val := congrArg (fun t : ↥T => t.val) h
    exact Heis.ext ((he a).1.trans (he b).1.symm) (Subtype.ext hz)
      ((he a).2.2.trans (he b).2.2.symm)
  simpa only [Fintype.card_coe,S,T] using Fintype.card_le_of_injective f hf

theorem frame_bound
    (hu : ((p^j : ℕ):ℝ)^4 ≤ 3 * (Fintype.card (ℍ[ZMod (p^j)])ˣ : ℝ))
    (hd : ∀ z : Fin 5 → ℍ[ZMod (p^j)],
      ((univ.filter fun w => w+w = z+z).card:ℝ) ≤ if p = 2 then (2:ℝ)^20 else 1) :
    ((p:ℝ)^j)^20 ≤ (if p = 2 then (2:ℝ)^20 else 1) * 3 * (p:ℝ)^j *
      (univ.image (A.read j)).card := by
  let T := univ.image (A.read j)
  let d := if p = 2 then (2:ℝ)^20 else 1
  have hm (x : A.Fiber j) (_ : x ∈ univ) : A.read j x ∈ T :=
    mem_image_of_mem _ (mem_univ _)
  have hc : (Fintype.card (A.Fiber j) : ℝ) ≤ T.card * d := by
    calc
      _ = ∑ x : A.Fiber j, (1:ℝ) := by simp
      _ = ∑ y ∈ T, ∑ x with A.read j x = y, (1:ℝ) :=
        (sum_fiberwise_of_maps_to hm _).symm
      _ ≤ ∑ _ ∈ T, d := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact (Nat.cast_le.mpr (A.read_fiber x)).trans (hd x.z.val)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hf := A.fiber_size hu
  rw [Nat.cast_pow] at hf
  apply hf.trans
  apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3 * (p:ℝ)^j)).trans_eq
  unfold T d
  ring

end IntegralFrame


namespace System

open FiniteBorsuk.Hurwitz.Lattice

variable (A : System)

lemma order_exponent_pos {i : Frequency} (p : Factors i) : 0 < exponent p :=
  (Nat.mem_primeFactors.mp p.prop).1.factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp p.prop).2.2 (Nat.mem_primeFactors.mp p.prop).2.1

theorem localSizes : A.LocalSizes (2^20) := by
  intro i p
  have hj := order_exponent_pos p
  exact (A (factorPrime p).val).frame_bound
    (unit_card_lower _ (exponent p) hj) (double_card _ _ hj)

theorem full_density : A.FrameFull (2^20) :=
  A.frameFull_of_size (A.fullSize_of_local (by norm_num) A.localSizes)

theorem uniform_of_frameRows [MeasurableSpace A.Base] [BorelSpace A.Base]
    {P : ℝ} (hp : 0 ≤ P) (hr : A.FrameRows P) :
    A.cylinders.UniformBound (2^20*P*2^20) :=
  A.frame_estimates hp (by positivity) hr A.full_density

end System
end FiniteBorsuk.Hurwitz.Chart.Local
