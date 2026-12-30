import LeanShadow.AreaVariations

/-!
# The logarithmic penalty along an exponential flow

The squared norm is positive along the entire orbit of a unit vector.
Writing the penalty as half its logarithm gives a second variation
which is twice the squared norm of the perpendicular component.
The image area is twice differentiable by the normalized density
integrals, even when the boundary of the set is irregular.
-/

noncomputable section

open MeasureTheory Set
open ShadowVerification ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace

namespace FiniteBorsuk.RankCap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => Sphere E

def logFlow (L : E →L[ℝ] E) (x : S) (t : ℝ) :=
  Real.log ‖flowEquiv L t x.val‖

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem logFlow_zero (L : E →L[ℝ] E) (x : S) : logFlow L x 0 = 0 := by
  rw [logFlow, flowEquiv_apply, flow_zero, mem_sphere_zero_iff_norm.mp x.prop, Real.log_one]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem logFlow_eq (L : E →L[ℝ] E) (x : S) :
    logFlow L x = fun t => Real.log (flowNormSq L x.val t) / 2 := by
  funext t
  rw [logFlow, flowEquiv_apply, flowNormSq, real_inner_self_eq_norm_sq, Real.log_pow]
  push_cast
  ring

theorem logFlow_hasDeriv (L : E →L[ℝ] E) (x : S) (t : ℝ) :
    HasDerivAt (logFlow L x)
      (flowNormSqD L x.val t / flowNormSq L x.val t / 2) t := by
  rw [logFlow_eq]
  exact ((flowNormSq_hasDeriv L x.val t).log
    (flowNormSq_ne_zero L x.val (unit_ne_zero x) t)).div_const 2

theorem logFlow_diff (L : E →L[ℝ] E) (x : S) (t : ℝ) : DifferentiableAt ℝ (logFlow L x) t :=
  (logFlow_hasDeriv L x t).differentiableAt

theorem logFlow_first (L : E →L[ℝ] E) (x : S) :
    deriv (logFlow L x) 0 = ⟪x.val,L x.val⟫ := by
  rw [(logFlow_hasDeriv L x 0).deriv, flowNormSqD, flowNormSq, flow_zero, flow_zero,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.prop]
  ring

theorem logFlow_second (L : E →L[ℝ] E) (x : S)
    (hs : ∀ u v, ⟪L u,v⟫ = ⟪u,L v⟫) :
    HasDerivAt (deriv (logFlow L x))
      (2 * (‖L x.val‖^2 - ⟪x.val,L x.val⟫^2)) 0 := by
  have he : deriv (logFlow L x) =
      fun t => flowNormSqD L x.val t / flowNormSq L x.val t / 2 :=
    funext fun t => (logFlow_hasDeriv L x t).deriv
  rw [he]
  have hd := ((flowNormSqD_hasDeriv_zero L x.val hs).fun_div
    (flowNormSq_hasDeriv L x.val 0) (flowNormSq_ne_zero L x.val (unit_ne_zero x) 0)).div_const 2
  convert! hd using 1
  simp only [flowNormSqD, flowNormSq, flow_zero, ← hs x.val (L x.val),
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.prop]
  ring

private theorem area_ratio_eq (L : E →L[ℝ] E) {A : Set S} (hA : MeasurableSet A) :
    (fun t => transformedArea volume A (flowEquiv L t)) =
      fun t => densityIntegral (probability volume) A (Module.finrank ℝ E : ℝ) L t /
        densityIntegral (probability volume) univ (Module.finrank ℝ E : ℝ) L t :=
  funext (exponential_area_ratio volume L A hA)

theorem area_diff (L : E →L[ℝ] E) {A : Set S} (hA : MeasurableSet A) (t : ℝ) :
    DifferentiableAt ℝ (fun t => transformedArea volume A (flowEquiv L t)) t := by
  rw [area_ratio_eq L hA]
  exact ((densityIntegral_hasDeriv _ _ _ _ _).fun_div
    (densityIntegral_hasDeriv _ _ _ _ _) (whole_densityIntegral_ne_zero volume L t)).differentiableAt

private theorem density_diff2 (L : E →L[ℝ] E) (A : Set S) (N : ℝ) :
    DifferentiableAt ℝ (deriv (densityIntegral (probability volume) A N L)) 0 := by
  have he : deriv (densityIntegral (probability volume) A N L) =
      fun t => ∫ x in A, densityD N L x.val t ∂probability volume :=
    funext fun t => (densityIntegral_hasDeriv _ _ _ _ t).deriv
  rw [he]
  exact (densityIntegralD_hasDeriv _ A N L 0).differentiableAt

private theorem quotient_diff2 {f g : ℝ → ℝ}
    (hf : ∀ t, DifferentiableAt ℝ f t) (hg : ∀ t, DifferentiableAt ℝ g t)
    (hn : ∀ t, g t ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv f) 0) (hg' : DifferentiableAt ℝ (deriv g) 0) :
    DifferentiableAt ℝ (deriv (fun t => f t / g t)) 0 := by
  have he : deriv (fun t => f t / g t) =
      fun t => (deriv f t * g t - f t * deriv g t) / g t ^ 2 :=
    funext fun t => ((hf t).hasDerivAt.fun_div (hg t).hasDerivAt (hn t)).deriv
  rw [he]
  exact ((hf'.mul (hg 0)).sub ((hf 0).mul hg')).div ((hg 0).pow 2) (pow_ne_zero 2 (hn 0))

theorem area_diff2 (L : E →L[ℝ] E) {A : Set S} (hA : MeasurableSet A) :
    DifferentiableAt ℝ (deriv (fun t => transformedArea volume A (flowEquiv L t))) 0 := by
  rw [area_ratio_eq L hA]
  exact quotient_diff2
    (fun t => (densityIntegral_hasDeriv _ _ _ _ t).differentiableAt)
    (fun t => (densityIntegral_hasDeriv _ _ _ _ t).differentiableAt)
    (whole_densityIntegral_ne_zero volume L) (density_diff2 L A _) (density_diff2 L univ _)

end FiniteBorsuk.RankCap
