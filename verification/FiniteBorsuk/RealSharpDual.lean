import FiniteBorsuk.RealSharpLaws

/-!
# The radical of a character on the rank-(d−2) complement

The factor four appears in the mixed term of the chart pairing.
-/

noncomputable section
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact integralBorel residueTopology residueDiscrete digitsMetric

variable (A : System d)

def perpendicular (b : A.Params) : IntegralSpace := fun i p => (b p).val i

def annihilator (χ : GlobalFrequency) : Set A.Params :=
  {w₀ | ∀ b : A.Params, χ.val (4 * (A.perpendicular b ⬝ᵥ A.perpendicular w₀)) = 1}

theorem continuous_perpendicular : Continuous A.perpendicular :=
  continuous_pi fun i => continuous_pi fun p =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_apply p))

section Frequency

/-- Precomposition by multiplication is again a finite-level frequency. -/
private def scaleFreq (χ : GlobalFrequency) (a : ScalarRing) : GlobalFrequency :=
  ⟨fun x => χ.val (a*x), by
    obtain ⟨j, b, hb⟩ := χ.prop
    refine ⟨j, fun p => b p * PadicInt.toZModPow j (a p.val), ?_⟩
    funext x
    rw [← hb]
    simp only [evaluateFrequency, phase, Pi.mul_apply, map_mul, mul_assoc]⟩

private theorem scaleFreq_apply {χ : GlobalFrequency} {x y : ScalarRing}
    (h : χ.val x = χ.val y) (z : ScalarRing) : χ.val (x*z) = χ.val (y*z) := by
  have he : scaleFreq χ x = scaleFreq χ y :=
    frequency_ext (by simpa only [scaleFreq, mul_one])
  exact congrArg (fun ψ : GlobalFrequency => ψ.val z) he

private theorem dual_add (χ : GlobalFrequency) (x y : ScalarRing) :
    χ.val (x+y) = χ.val x * χ.val y := by
  obtain ⟨j, b, hb⟩ := χ.prop
  rw [← hb]
  simp only [evaluateFrequency, phase, Pi.add_apply, map_add, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

private theorem dual_zero (χ : GlobalFrequency) : χ.val 0 = 1 := by
  obtain ⟨j, b, hb⟩ := χ.prop
  rw [← hb]
  simp [evaluateFrequency, phase, AddChar.map_zero_eq_one]

private theorem dual_ne (χ : GlobalFrequency) (x : ScalarRing) : χ.val x ≠ 0 := by
  intro h
  have he := dual_add χ x (-x)
  rw [add_neg_cancel, dual_zero, h, zero_mul] at he
  exact one_ne_zero he

private theorem dual_nat (χ : GlobalFrequency) (n : ℕ) :
    χ.val (n : ScalarRing) = χ.val 1 ^ n := by
  induction n with
  | zero => simp [dual_zero]
  | succ n ih => rw [Nat.cast_succ, dual_add, ih, pow_succ]

private theorem dual_pow (χ : GlobalFrequency) (x : ScalarRing) :
    χ.val x ^ denominator χ = 1 := by
  have he : χ.val (denominator χ : ScalarRing) = χ.val 0 := by
    rw [dual_nat, dual_zero]
    exact pow_orderOf_eq_one _
  have h := scaleFreq_apply he x
  rw [zero_mul, dual_zero, mul_comm] at h
  have ht := dual_nat (scaleFreq χ x) (denominator χ)
  simp only [scaleFreq, mul_one] at ht
  exact ht.symm.trans h

private theorem denominator_scale (χ : GlobalFrequency) :
    denominator χ ≤ 4 * denominator (scaleFreq χ 4) := by
  have hp := denominator_pos (scaleFreq χ 4)
  apply Nat.le_of_dvd (by positivity)
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul]
  have ht := dual_nat χ 4
  norm_num at ht
  rw [← ht]
  simpa only [denominator, scaleFreq, mul_one] using pow_orderOf_eq_one (χ.val 4)

end Frequency

/-- Simultaneous local projection from the full profinite lattice. -/
private def orthProj (x : IntegralSpace) : A.Params :=
  fun p => (A p).plane.proj (fun i => x i p)

private def coeffU (x : IntegralSpace) : ScalarRing :=
  fun p => (fun i => x i p) ⬝ᵥ (A p).plane.v

private def coeffV (x : IntegralSpace) : ScalarRing :=
  fun p => (fun i => x i p) ⬝ᵥ (A p).plane.u

private theorem orthProj_pairing (x : IntegralSpace) (w₀ : A.Params) :
    A.perpendicular (A.orthProj x) ⬝ᵥ A.perpendicular w₀ = x ⬝ᵥ A.perpendicular w₀ := by
  funext p
  have he : ((A p).plane.proj (fun i => x i p)).val ⬝ᵥ (w₀ p).val =
      (fun i => x i p) ⬝ᵥ (w₀ p).val := by
    have hd := (A p).plane.mem_L.mp (w₀ p).prop
    simp only [Plane.proj, sub_dotProduct, smul_dotProduct,
      dotProduct_comm (A p).plane.u (w₀ p).val, dotProduct_comm (A p).plane.v (w₀ p).val,
      hd.1, hd.2, smul_zero, sub_zero]
  simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
  exact he

private theorem recover_coord (x : IntegralSpace) (i : Fin d) :
    x i = A.perpendicular (A.orthProj x) i +
      A.coeffU x * (fun p : Nat.Primes => (A p).plane.u i) +
      A.coeffV x * (fun p : Nat.Primes => (A p).plane.v i) := by
  funext p
  simp only [perpendicular, orthProj, coeffU, coeffV, Plane.proj, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  abel

private theorem test_coord (χ : GlobalFrequency) {w₀ : A.Params} (hd : w₀ ∈ A.annihilator χ)
    (i : Fin d) : (scaleFreq χ 4).val (A.perpendicular w₀ i) = 1 := by
  have h := hd (A.orthProj (Pi.single i 1))
  rw [A.orthProj_pairing, single_dotProduct, one_mul] at h
  exact h

private def vecNat {r : ℕ} (x : Fin d → Fin r) : IntegralSpace :=
  fun i => ((x i).val : ScalarRing)

/-- Two missing coordinates suffice to distinguish all the translates
that hit any one fiber of the annihilator. -/
private theorem distinct_shifts (χ : GlobalFrequency) (w₀ : A.Params)
    {x y : Fin d → Fin (denominator (scaleFreq χ 4))}
    (hx : A.orthProj (vecNat x) + w₀ ∈ A.annihilator χ)
    (hy : A.orthProj (vecNat y) + w₀ ∈ A.annihilator χ)
    (hu : (scaleFreq χ 4).val (A.coeffU (vecNat x)) =
      (scaleFreq χ 4).val (A.coeffU (vecNat y)))
    (hv : (scaleFreq χ 4).val (A.coeffV (vecNat x)) =
      (scaleFreq χ 4).val (A.coeffV (vecNat y))) : x = y := by
  let ψ := scaleFreq χ 4
  funext i
  have hp : ψ.val (A.perpendicular (A.orthProj (vecNat x)) i) =
      ψ.val (A.perpendicular (A.orthProj (vecNat y)) i) := by
    have he := (A.test_coord χ hx i).trans (A.test_coord χ hy i).symm
    change ψ.val (A.perpendicular (A.orthProj (vecNat x)) i + A.perpendicular w₀ i) =
      ψ.val (A.perpendicular (A.orthProj (vecNat y)) i + A.perpendicular w₀ i) at he
    rw [dual_add, dual_add] at he
    exact mul_right_cancel₀ (dual_ne ψ _) he
  have he : ψ.val (vecNat x i) = ψ.val (vecNat y i) := by
    rw [A.recover_coord (vecNat x) i, A.recover_coord (vecNat y) i,
      dual_add, dual_add ψ (_ + _) _, dual_add, dual_add ψ (A.perpendicular _ _) _,
      hp, scaleFreq_apply hu, scaleFreq_apply hv]
  change ψ.val ((x i).val : ScalarRing) = ψ.val ((y i).val : ScalarRing) at he
  rw [dual_nat, dual_nat] at he
  exact Fin.ext (pow_injOn_Iio_orderOf (x := ψ.val 1) (x i).isLt (y i).isLt he)

open Polynomial in
private theorem shift_count (χ : GlobalFrequency) (w₀ : A.Params) :
    (Finset.univ.filter (fun x : Fin d → Fin (denominator (scaleFreq χ 4)) =>
      A.orthProj (vecNat x) + w₀ ∈ A.annihilator χ)).card ≤
      (denominator (scaleFreq χ 4))^2 := by
  let ψ := scaleFreq χ 4
  let R := nthRootsFinset (denominator ψ) (1 : ℂ)
  have hr : R.card ≤ denominator ψ := by
    unfold R
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hm (z : ScalarRing) : ψ.val z ∈ R :=
    (mem_nthRootsFinset (denominator_pos ψ) _).mpr (dual_pow ψ z)
  have hb : (R ×ˢ R).card ≤ (denominator ψ)^2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hr hr
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x => (ψ.val (A.coeffU (vecNat x)), ψ.val (A.coeffV (vecNat x)))) ?_ ?_) hb
  · exact fun _ _ => Finset.mem_product.mpr ⟨hm _, hm _⟩
  · exact fun _ hx _ hy he => A.distinct_shifts χ w₀ (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 (Prod.mk.inj he).1 (Prod.mk.inj he).2

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

theorem annihilator_measurable (χ : GlobalFrequency) : MeasurableSet (A.annihilator χ) := by
  have he : A.annihilator χ = ⋂ b : A.Params,
      {w₀ | χ.val (4 * (A.perpendicular b ⬝ᵥ A.perpendicular w₀)) = 1} := by
    ext w₀
    simp [annihilator]
  rw [he]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro b
  exact isClosed_eq ((frequency_continuous χ).comp
    (continuous_const.mul (continuous_const.dotProduct A.continuous_perpendicular)))
    continuous_const

private theorem translated_mass {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {E : Set G} (hm : MeasurableSet E) {r : ℕ}
    (shift : (Fin d → Fin r) → G)
    (hc : ∀ w₀ : G, (Finset.univ.filter (fun x => shift x + w₀ ∈ E)).card ≤ r^2) :
    (r : ℝ)^d * μ.real E ≤ (r : ℝ)^2 := by
  let f : G → ℝ := E.indicator 1
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hm
  let g (x : Fin d → Fin r) (w₀ : G) := f (shift x + w₀)
  have hg (x : Fin d → Fin r) (_ : x ∈ Finset.univ) : Integrable (g x) μ :=
    (measurePreserving_add_left μ (shift x)).integrable_comp_of_integrable hi
  have he (x : Fin d → Fin r) : (∫ w₀, g x w₀ ∂μ) = μ.real E :=
    (integral_add_left_eq_self f (shift x)).trans (integral_indicator_one hm)
  have hb (w₀ : G) : (∑ x, g x w₀) ≤ (r : ℝ)^2 := by
    simp only [g, f, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast hc w₀
  have ht := integral_mono (integrable_finsetSum _ hg) (integrable_const _) hb
  rw [integral_finsetSum _ hg] at ht
  simpa only [he, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] using ht

/-- Average the translate count over Haar probability. For the character
scaled by four, of order r, at most r² out of rᵈ shifts can contribute at
any parameter. The original character has order at most 4r. -/
theorem annihilator_mass (χ : GlobalFrequency) :
    A.law.real (A.annihilator χ) ≤ (4 / (denominator χ : ℝ)) ^ (d-2) := by
  let r := denominator (scaleFreq χ 4)
  have ht := translated_mass (r := r) A.law (A.annihilator_measurable χ)
    (fun x => A.orthProj (vecNat x)) (A.shift_count χ)
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (denominator_pos _)
  have hq : (0 : ℝ) < denominator χ := Nat.cast_pos.mpr (denominator_pos χ)
  have hd : (denominator χ : ℝ) ≤ 4 * r := by exact_mod_cast denominator_scale χ
  calc
    _ ≤ (1 / (r : ℝ)) ^ (d-2) := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (r : ℝ)^2 by positivity)
      rw [mul_left_comm, ← pow_add, mul_one, mul_comm]
      rwa [show 2 + (d-2) = d by have := d_ge; omega]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hr hq, one_mul]
      exact hd

end FiniteBorsuk.RealSharp.System
end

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
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact

section Probability
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem row_decay {D : Set (X × X)} (hD : MeasurableSet D)
    (F : X → X → ℂ) (hF : Measurable (Function.uncurry F))
    (hF1 : ∀ x y, ‖F x y‖ ≤ 1)
    (hzero : ∀ x z, (x,z) ∉ D → (∫ y, F x y * conj (F z y) ∂μ) = 0)
    : (∫ y, ‖∫ x, F x y ∂μ‖^2 ∂μ) ≤ (μ.prod μ).real D := by
  let u (y : X) := ∫ x, F x y ∂μ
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
  change (∫ y, ‖u y‖^2 ∂μ) ≤ _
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

variable (A : System d)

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
    (u v : IntegralSpace) (f : A.Params → ℂ) (hf : Measurable f) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    (∫ y, ‖∫ x, χ.val ((A.chartVector x + u) ⬝ᵥ (A.chartVector y + v)) *
      f x ∂A.law‖^2 ∂A.law) ≤ A.law.real (A.annihilator χ) := by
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
    (A.row_vanish χ u v f)

end FiniteBorsuk.RealSharp.System
end
