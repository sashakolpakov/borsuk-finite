import FiniteBorsuk.RationalMetric
import PointCount.Projector

/-! Rational trace bounds and the one extra coordinate for the open
conditions in Section 1. The base type can already include any
closed equations, for example the independence equations. -/
open PointCount Configuration
namespace FiniteBorsuk.ProjectorEquations

theorem overlap {x y : Vector9} (hx : x ≠ 0) (hy : y ≠ 0) :
    let d := Projector.trace (Projector.mul (Projector.P x) (Projector.P y))
    d ∈ Set.Icc (0:ℚ) 1 ∧ squaredDistance (coordinates x) (coordinates y) = 2-2*d := by
  have e : squaredDistance (coordinates x) (coordinates y) =
      2 - 2 * Projector.trace (Projector.mul (Projector.P x) (Projector.P y)) := by
    rw [squaredDistance_formula hx hy,Projector.trace_mul,mul_div_assoc]
  refine ⟨⟨?_,?_⟩,e⟩
  · rw [Projector.trace_mul]
    have a : 0 < (dot x x : ℚ) := by exact_mod_cast dot_pos hx
    have b : 0 < (dot y y : ℚ) := by exact_mod_cast dot_pos hy
    positivity
  · have h : (0:ℚ) ≤ squaredDistance (coordinates x) (coordinates y) := by
      have h0 := sq_nonneg (dist (RationalProjector.realize (coordinates x))
        (RationalProjector.realize (coordinates y)))
      rw [RationalProjector.dist_sq] at h0
      exact_mod_cast h0
    rw [e] at h
    linarith

variable {X ι : Type*} [Fintype ι] (f : X → ι → ℚ)

private theorem nonzero_product (x : X) : (∏ i, f x i) ≠ 0 ↔ ∀ i, f x i ≠ 0 := by
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,forall_true_left]

theorem unique_extra (x : X) :
    (∀ i, f x i ≠ 0) ↔ ∃! u : ℚ, u * ∏ i, f x i = 1 := by
  rw [← nonzero_product f x]
  constructor
  · intro h
    refine ⟨(∏ i, f x i)⁻¹,inv_mul_cancel₀ h,fun u hu => ?_⟩
    exact mul_right_cancel₀ h (hu.trans (inv_mul_cancel₀ h).symm)
  · rintro ⟨u,hu,_⟩ he
    rw [he,mul_zero] at hu
    exact zero_ne_one hu

/-- A count-preserving bijection, with the tuple unchanged. -/
noncomputable def adjoin :
    {x : X // ∀ i, f x i ≠ 0} ≃ {z : X × ℚ // z.2 * ∏ i, f z.1 i = 1} where
  toFun x := ⟨(x.val,(∏ i, f x.val i)⁻¹), inv_mul_cancel₀ ((nonzero_product f x.val).mpr x.property)⟩
  invFun z := ⟨z.val.1,(nonzero_product f z.val.1).mp (fun h =>
    zero_ne_one ((mul_zero z.val.2).symm.trans ((congrArg (z.val.2 * ·) h.symm).trans z.property)))⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    change (∏ i, f z.val.1 i)⁻¹ = z.val.2
    have h : (∏ i, f z.val.1 i) ≠ 0 := by
      intro h
      have he := z.property
      rw [h,mul_zero] at he
      exact zero_ne_one he
    exact mul_right_cancel₀ h ((inv_mul_cancel₀ h).trans z.property.symm)

end FiniteBorsuk.ProjectorEquations
