module

public import FiniteBorsuk.HurwitzNeighborhood

/-!
# Uniformity on the finite images of the quaternionic chart

The chart determines the unit, the imaginary coordinate and twice the
middle coordinate. At two the last coordinate may lose a bit. Equality of
outputs is invariant under left translation, so the fibers still all have
the same size. Haar averaging on a finite quotient consequently computes
an unweighted average over the distinct outputs.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Chart.Local

open MeasureTheory
open scoped Quaternion Classical

namespace Heis

variable {R ι : Type*} [CommRing R] [Fintype ι] {u v : ι → ℍ[R]}

private theorem doubled_norm {z w : ι → ℍ[R]} (h : z + z = w + w) :
    2 * form z z = 2 * form w w := by
  calc
    _ = form (z+z) z := by rw [form_add_left, two_mul]
    _ = form w (z+z) := by rw [h, form_add_left, ← h, form_add_right]
    _ = _ := by rw [h, form_add_right, two_mul]

private theorem doubled_cross (a : middle u v) {z w : middle u v}
    (h : z.val + z.val = w.val + w.val) : c a z = c a w := by
  have hm := congrArg (fun x => (form a.val x).im) h
  simp only [form_add_right, Quaternion.im_add] at hm
  change 4 * (form a.val z.val).im = 4 * (form a.val w.val).im
  rw [show (4 : ℍ[R]) = 2 * 2 by norm_num, mul_assoc, mul_assoc, two_mul, two_mul, hm, two_mul, two_mul]

/-- Exact fiber test, including the case of residue characteristic two. -/
theorem point_eq_iff (h : Hyperbolic u v) (x y : Heis u v) :
    point (equiv x) = point (equiv y) ↔
      x.r = y.r ∧ x.z.val + x.z.val = y.z.val + y.z.val ∧ x.t = y.t := by
  change Y u v x.z.val x.t x.r.val = Y u v y.z.val y.t y.r.val ↔ _
  have hs (z : ι → ℍ[R]) : scale z 2 = z + z := funext fun i => mul_two _
  constructor
  · intro he
    have hr := congrArg (form v) he
    rw [recover_unit h x.z.property, recover_unit h y.z.property] at hr
    have hX : X u v x.z.val x.t = X u v y.z.val y.t := by
      rw [hr] at he
      exact funext fun i => y.r.isUnit.mul_left_inj.mp (congrFun he i)
    have hc := congrArg (form u) hX
    rw [recover_coefficient h x.z.property, recover_coefficient h y.z.property] at hc
    rw [X, X, hc, hs, hs] at hX
    have hz := add_left_cancel (add_right_cancel hX)
    rw [doubled_norm hz] at hc
    exact ⟨Units.ext hr, hz, sub_left_inj.mp hc⟩
  · rintro ⟨hr,hz,ht⟩
    rw [Y, Y, X, X, hr, ht, hs, hs, hz, doubled_norm hz]

/-- Left translation preserves the partition into fibers of the chart. -/
theorem point_eq_mul (h : Hyperbolic u v) (a x y : Heis u v) :
    point (equiv x) = point (equiv y) ↔ point (equiv (a*x)) = point (equiv (a*y)) := by
  have aux (b x y : Heis u v) (he : point (equiv x) = point (equiv y)) :
      point (equiv (b*x)) = point (equiv (b*y)) := by
    obtain ⟨hr,hz,ht⟩ := (point_eq_iff h x y).mp he
    rw [point_eq_iff h, mul_r, mul_r, hr, mul_t, mul_t, ht, doubled_cross b.z hz]
    refine ⟨rfl, ?_, rfl⟩
    change (b.z.val+x.z.val)+(b.z.val+x.z.val) = (b.z.val+y.z.val)+(b.z.val+y.z.val)
    rw [add_add_add_comm, hz, add_add_add_comm]
  exact ⟨aux a x y, fun he => by simpa using aux a⁻¹ _ _ he⟩

end Heis

section Finite

variable {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (f : G → α) (h : ∀ a x y, f x = f y ↔ f (a*x) = f (a*y))

include h

theorem equal_fibers (x y : G) :
    (Finset.univ.filter fun z => f z = f x).card =
      (Finset.univ.filter fun z => f z = f y).card := by
  refine Finset.card_equiv (Equiv.mulLeft (y*x⁻¹)) fun z => ?_
  simpa [mul_assoc] using h (y*x⁻¹) z x

/-- A finite group average descends to a uniform average on the image. -/
theorem uniform_image (g : α → ℝ) :
    (∑ x, g (f x)) / Fintype.card G =
      (∑ y ∈ Finset.univ.image f, g y) / (Finset.univ.image f).card := by
  let N := (Finset.univ.filter fun z => f z = f 1).card
  have hn : (N : ℝ) ≠ 0 := by
    have hp : 0 < N := Finset.card_pos.mpr ⟨1, by simp⟩
    positivity
  have he (g : α → ℝ) : (∑ x, g (f x)) = N * ∑ y ∈ Finset.univ.image f, g y := by
    have hm (x : G) (hx : x ∈ Finset.univ) : f x ∈ Finset.univ.image f :=
      Finset.mem_image_of_mem f hx
    rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    change _ = (↑(Finset.univ.filter fun z => f z = f 1).card : ℝ) * g (f x)
    rw [equal_fibers f h 1 x, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz => congrArg g (Finset.mem_filter.mp hz).2
  have hc : (Fintype.card G : ℝ) = N * (Finset.univ.image f).card := by
    simpa using he (fun _ => 1)
  rw [he, hc, mul_div_mul_left _ _ hn]

end Finite

namespace System

attribute [local instance] primeFact

variable (A : System)

theorem projection_continuous (S : Finset Nat.Primes) (j : ℕ) :
    Continuous (A.projection S j) :=
  continuous_pi fun p => ((A p.val).proj_continuous j).comp (continuous_apply p.val)

variable [MeasurableSpace A.Base] [BorelSpace A.Base]

/-- Projecting the Haar probability gives each residue the same mass. -/
theorem integral_projection (S : Finset Nat.Primes) (j : ℕ) (g : A.Residues S j → ℝ) :
    (∫ x, g (A.projection S j x) ∂A.law) = (∑ x, g x) / Fintype.card (A.Residues S j) := by
  have := A.compact
  let π := A.projection S j
  choose lift hlift using A.onto S j
  let q (t : A.Residues S j) (x : A.Base) := g (π (lift t * x))
  have hg : Continuous (fun x => g (π x)) :=
    continuous_of_discreteTopology.comp (A.projection_continuous S j)
  have hq (t : A.Residues S j) (_ : t ∈ Finset.univ) : Integrable (q t) A.law :=
    (hg.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (t : A.Residues S j) : (∫ x, q t x ∂A.law) = ∫ x, g (π x) ∂A.law :=
    integral_mul_left_eq_self (fun x => g (π x)) (lift t)
  have hs (x : A.Base) : ∑ t, q t x = ∑ t, g t := by
    simp only [q, π, map_mul, hlift]
    exact Equiv.sum_comp (Equiv.mulRight (A.projection S j x)) g
  rw [eq_div_iff (by positivity : (Fintype.card (A.Residues S j) : ℝ) ≠ 0), mul_comm]
  have e := integral_finsetSum _ hq
  simp only [hs, hi, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at e
  exact e.symm

end System

end FiniteBorsuk.Hurwitz.Chart.Local
