import FiniteBorsuk.RealLaws
import FiniteBorsuk.RealDual

/-!
# Arithmetic character cancellation

Cauchy–Schwarz in the outer integral leaves a correlation of two rows.
Off the annihilator, translating the free variable multiplies that
correlation by a nontrivial scalar. Haar invariance forces it to vanish.
The calculation permits independent offsets in the two chart vectors.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact

section Probability
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem square_integrable {u : X → ℂ} (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ 1) : Integrable (fun x => ‖u x‖^2) μ := by
  refine Integrable.of_bound ((hu.norm.pow_const 2).aestronglyMeasurable) 1 ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hb x)

private theorem mean_square {u : X → ℂ} (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ ≤ 1) :
    ‖∫ x, u x ∂μ‖^2 ≤ ∫ x, ‖u x‖^2 ∂μ := by
  have hi : Integrable u μ :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall hb)
  let a := ∫ x, ‖u x‖ ∂μ
  have h : (∫ x, 2 * a * ‖u x‖ - a^2 ∂μ) ≤ ∫ x, ‖u x‖^2 ∂μ :=
    integral_mono ((hi.norm.const_mul _).sub (integrable_const _))
      (square_integrable μ hu hb) (fun x => by nlinarith only [sq_nonneg (‖u x‖ - a)])
  rw [integral_sub (hi.norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at h
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm u) 2)
  change a^2 ≤ _
  change 2 * a * a - a^2 ≤ _ at h
  linarith only [h]

private theorem row_decay {D : Set (X × X)} (hD : MeasurableSet D)
    (F : X → X → ℂ) (hF : Measurable (Function.uncurry F))
    (hF1 : ∀ x y, ‖F x y‖ ≤ 1)
    (hzero : ∀ x z, (x,z) ∉ D → (∫ y, F x y * conj (F z y) ∂μ) = 0)
    (g : X → ℂ) (hg : Measurable g) (hg1 : ∀ y, ‖g y‖ ≤ 1) :
    ‖∫ y, ∫ x, F x y * g y ∂μ ∂μ‖ ≤ Real.sqrt ((μ.prod μ).real D) := by
  let u (y : X) := ∫ x, F x y ∂μ
  have hu : Measurable u := (hF.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  have hu1 (y : X) : ‖u y‖ ≤ 1 := by
    simpa [Measure.real, u] using norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun x => F x y) (Eventually.of_forall (fun x => hF1 x y))
  have hle (y : X) : ‖u y * g y‖ ≤ ‖u y‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hg1 y)
  have hb (y : X) : ‖u y * g y‖ ≤ 1 := (hle y).trans (hu1 y)
  apply Real.le_sqrt_of_sq_le
  simp_rw [integral_mul_const]
  apply le_trans (mean_square μ (hu.mul hg) hb)
  apply le_trans (integral_mono (square_integrable μ (hu.mul hg) hb)
    (square_integrable μ hu hu1) (fun y => pow_le_pow_left₀ (norm_nonneg _) (hle y) 2))
  let R (y : X) (p : X × X) := F p.1 y * conj (F p.2 y)
  have hm : Measurable (Function.uncurry R) :=
    (hF.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (Complex.conjCLE.continuous.measurable.comp
        (hF.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hR (y : X) (p : X × X) : ‖R y p‖ ≤ 1 := by
    unfold R
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hF1 _ _)).trans (hF1 _ _)
  have hI : Integrable (Function.uncurry R) (μ.prod (μ.prod μ)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun t => hR t.1 t.2)
  have he (y : X) : (↑(‖u y‖^2) : ℂ) = ∫ p, R y p ∂μ.prod μ := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    exact ((integral_prod_mul (μ := μ) (ν := μ) (fun x => F x y)
      (fun z => conj (F z y))).trans (by rw [integral_conj])).symm
  have hs : (↑(∫ y, ‖u y‖^2 ∂μ) : ℂ) = ∫ p, ∫ y, R y p ∂μ ∂μ.prod μ := by
    rw [← integral_complex_ofReal, ← integral_integral_swap hI]
    exact integral_congr_ae (Eventually.of_forall he)
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hs, ← integral_indicator_one hD]
  refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).indicator hD) ?_
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ D
  · rw [Set.indicator_of_mem hp]
    simpa [Measure.real] using norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun y => R y p) (Eventually.of_forall (fun y => hR y p))
  · rw [Set.indicator_of_notMem hp]
    change ‖∫ y, F p.1 y * conj (F p.2 y) ∂μ‖ ≤ 0
    rw [hzero _ _ hp, norm_zero]

end Probability

theorem frequency_norm (χ : GlobalFrequency) (x : ScalarRing) : ‖χ.val x‖ = 1 := by
  obtain ⟨j, a, ha⟩ := χ.prop
  rw [← ha]
  exact phase_norm _ _

theorem frequency_add (χ : GlobalFrequency) (x y : ScalarRing) :
    χ.val (x + y) = χ.val x * χ.val y := by
  obtain ⟨j, a, ha⟩ := χ.prop
  rw [← ha]
  simp only [evaluateFrequency, phase, Pi.add_apply, map_add, mul_add,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem frequency_sub (χ : GlobalFrequency) (x y : ScalarRing) :
    χ.val (x - y) = χ.val x * conj (χ.val y) := by
  conv_rhs => rw [show χ.val x = χ.val (x - y) * χ.val y by
    rw [← frequency_add, sub_add_cancel]]
  rw [mul_assoc, Complex.mul_conj, ← Complex.sq_norm, frequency_norm]
  simp

variable (A : System 9)

private theorem dot_apply (x y : IntegralSpace) (p : Nat.Primes) :
    (x ⬝ᵥ y) p = (fun i => x i p) ⬝ᵥ (fun i => y i p) := by
  simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]

/-- The chart pairing is the sum of two individual terms and one mixed term. -/
theorem chartVector_dot (x y : A.Params) :
    A.chartVector x ⬝ᵥ A.chartVector y =
      -2 * (A.perpendicular x ⬝ᵥ A.perpendicular x) -
      2 * (A.perpendicular y ⬝ᵥ A.perpendicular y) +
      4 * (A.perpendicular x ⬝ᵥ A.perpendicular y) := by
  funext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.ofNat_apply, dot_apply]
  change (A p).plane.chart (x p) ⬝ᵥ (A p).plane.chart (y p) =
    -2 * ((x p).val ⬝ᵥ (x p).val) - 2 * ((y p).val ⬝ᵥ (y p).val) +
      4 * ((x p).val ⬝ᵥ (y p).val)
  rw [Plane.chart_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (y p).val (x p).val]
  ring

private def form (u v : IntegralSpace) (x y : A.Params) :=
  (A.chartVector x + u) ⬝ᵥ (A.chartVector y + v)

private theorem mixed (u v : IntegralSpace) (x z b y : A.Params) :
    A.form u v x (b + y) - A.form u v z (b + y) =
      4 * (A.perpendicular b ⬝ᵥ A.perpendicular (x - z)) +
        (A.form u v x y - A.form u v z y) := by
  have h : A.perpendicular (b + y) = A.perpendicular b + A.perpendicular y := rfl
  have h' : A.perpendicular (x - z) = A.perpendicular x - A.perpendicular z := rfl
  simp only [form, add_dotProduct, dotProduct_add, chartVector_dot, h, h', dotProduct_sub,
    dotProduct_comm (A.perpendicular b) (A.perpendicular x),
    dotProduct_comm (A.perpendicular b) (A.perpendicular z)]
  ring

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

private theorem row_vanish (χ : GlobalFrequency) (u v : IntegralSpace)
    (f : A.Params → ℂ) (x z : A.Params) (hx : x - z ∉ A.annihilator χ) :
    (∫ y, (χ.val (A.form u v x y) * f x) *
      conj (χ.val (A.form u v z y) * f z) ∂A.law) = 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp hx
  let M := χ.val (4 * (A.perpendicular b ⬝ᵥ A.perpendicular (x - z)))
  let F (y : A.Params) :=
    (χ.val (A.form u v x y) * f x) * conj (χ.val (A.form u v z y) * f z)
  have he (y : A.Params) : F y =
      χ.val (A.form u v x y - A.form u v z y) * (f x * conj (f z)) := by
    unfold F
    rw [map_mul, frequency_sub]
    ring
  have htrans (y : A.Params) : F (b + y) = M * F y := by
    rw [he, he, mixed, frequency_add, mul_assoc]
  have hi : M * (∫ y, F y ∂A.law) = ∫ y, F y ∂A.law := by
    rw [← integral_const_mul]
    simp_rw [← htrans]
    exact integral_add_left_eq_self F b
  exact (mul_left_eq_self₀.mp hi).resolve_left hb

/-- For two independent Haar variables the exceptional differences
have precisely the measure of the annihilator. -/
private theorem difference_mass {T : Set A.Params} (hT : MeasurableSet T) :
    (A.law.prod A.law).real {p : A.Params × A.Params | p.1 - p.2 ∈ T} = A.law.real T := by
  let D := {p : A.Params × A.Params | p.1 - p.2 ∈ T}
  have hD : MeasurableSet D := (measurable_fst.sub measurable_snd) hT
  have he (z : A.Params) : A.law ((fun x => (x,z)) ⁻¹' D) = A.law T :=
    (measurePreserving_sub_right A.law z).measure_preimage hT.nullMeasurableSet
  change ((A.law.prod A.law) D).toReal = (A.law T).toReal
  rw [Measure.prod_apply_symm hD]
  simp only [he, lintegral_const, measure_univ, mul_one]

/-- Independent translations of the two chart vectors only change the
one-variable factors in the character. The annihilator is unchanged. -/
theorem arithmetic_decay_shift (χ : GlobalFrequency) (h : MeasurableSet (A.annihilator χ))
    (u v : IntegralSpace) (f g : A.Params → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ y, ‖g y‖ ≤ 1) :
    ‖∫ y, ∫ x, χ.val ((A.chartVector x + u) ⬝ᵥ (A.chartVector y + v)) *
      f x * g y ∂A.law ∂A.law‖ ≤ Real.sqrt (A.law.real (A.annihilator χ)) := by
  let F (x y : A.Params) := χ.val (A.form u v x y) * f x
  have hcont : Continuous (fun p : A.Params × A.Params => χ.val (A.form u v p.1 p.2)) :=
    (frequency_continuous χ).comp
      (((A.continuous_chartVector.comp continuous_fst).add continuous_const).dotProduct
        ((A.continuous_chartVector.comp continuous_snd).add continuous_const))
  have hF : Measurable (Function.uncurry F) := hcont.measurable.mul (hf.comp measurable_fst)
  have hF1 (x y : A.Params) : ‖F x y‖ ≤ 1 := by
    unfold F
    rw [norm_mul, frequency_norm, one_mul]
    exact hf1 x
  rw [← A.difference_mass h]
  exact row_decay A.law ((measurable_fst.sub measurable_snd) h) F hF hF1
    (A.row_vanish χ u v f) g hg hg1

theorem arithmetic_decay (χ : GlobalFrequency) (h : MeasurableSet (A.annihilator χ))
    (f g : A.Params → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ y, ‖g y‖ ≤ 1) :
    ‖∫ y, ∫ x, χ.val (A.chartVector x ⬝ᵥ A.chartVector y) *
      f x * g y ∂A.law ∂A.law‖ ≤ Real.sqrt (A.law.real (A.annihilator χ)) := by
  simpa only [add_zero] using A.arithmetic_decay_shift χ h 0 0 f g hf hg hf1 hg1

end FiniteBorsuk.RealTransfer.System
