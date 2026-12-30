import FiniteBorsuk.RealSharpDual
import FiniteBorsuk.RealSharpRiemann
import FiniteBorsuk.RealSharpTensor
import FiniteBorsuk.Plancherel

/-!
# Archimedean decay for angular and radial probabilities

The polar law maps to normalized Lebesgue measure on the Euclidean shell.
Positive radii allow the two bounded measurable weights to be transported
back to Euclidean space without changing their values almost everywhere.
-/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification.Spherical
open scoped Classical RealInnerProductSpace

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

def angularLaw : Measure (Angle × ℝ) :=
  (probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ)

instance : IsProbabilityMeasure angularLaw := by
  unfold angularLaw
  infer_instance

def pointOf (y : Angle × ℝ) : Fin d → ℝ :=
  fun i => (Set.projIcc (-1) 1 (by norm_num) (y.2 * y.1.val i)).val

theorem pointOf_continuous : Continuous pointOf := by
  refine continuous_pi fun i => continuous_subtype_val.comp (continuous_projIcc.comp ?_)
  exact continuous_snd.mul ((PiLp.continuous_apply 2 _ i).comp
    (continuous_subtype_val.comp continuous_fst))

def radial (y : Angle × ℝ) : Eucl := y.2 • y.1.val

private theorem radial_continuous : Continuous radial :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

private def domain : Set Eucl := (ofLp : Eucl → Fin d → ℝ) ⁻¹' shell

private theorem domain_measurable : MeasurableSet domain :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable shell_measurable

private theorem domain_volume : volume domain = volume shell :=
  (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage shell_measurable.nullMeasurableSet

private theorem domain_pos : volume domain ≠ 0 := by
  rw [domain_volume]
  exact (ENNReal.toReal_pos_iff.mp shell_vol).1.ne'

private theorem domain_finite : volume domain ≠ ⊤ := by
  rw [domain_volume]
  exact shell_finite

private def radialLaw := angularLaw.map radial

private instance : IsProbabilityMeasure radialLaw :=
  (Measure.isProbabilityMeasure_map_iff radial_continuous.measurable.aemeasurable).mpr
    inferInstance

private theorem radialLaw_eq :
    radialLaw = (volume domain)⁻¹ • volume.restrict domain := by
  have : IsFiniteMeasure (volume.restrict domain) := isFiniteMeasure_restrict.mpr domain_finite
  have : IsFiniteMeasure ((volume domain)⁻¹ • volume.restrict domain) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel domain_pos domain_finite]; simp⟩
  have hr := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage shell_measurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have h := polar_shell (fun x => F (toLp 2 x))
    (F.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  rw [← hr.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding,
    div_eq_inv_mul] at h
  rw [radialLaw, integral_map radial_continuous.measurable.aemeasurable
    F.continuous.aestronglyMeasurable, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, domain_volume]
  exact h.symm

theorem angular_ae :
    ∀ᵐ y ∂angularLaw, y.2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (radii_ae (d-1))

theorem pointOf_eq {y : Angle × ℝ} (hy : y.2 ∈ Set.Icc (1 / 2 : ℝ) 1) :
    pointOf y = ofLp (radial y) := by
  have h : ofLp (radial y) ∈ shell := by
    rw [shell_iff, toLp_ofLp, radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy.1),
      mem_sphere_zero_iff_norm.mp y.1.prop, mul_one]
    exact hy
  funext i
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
    (abs_le.mp (shell_bound h i)))

private theorem polar_inverse :
    ∃ p : Eucl → Angle × ℝ, Measurable p ∧ ∀ᵐ y ∂angularLaw, p (radial y) = y := by
  let e := (Subtype.val : ({0}ᶜ : Set Eucl) → Eucl) ∘ (homeomorphUnitSphereProd Eucl).symm
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Eucl)).compl).comp
      (homeomorphUnitSphereProd Eucl).symm.measurableEmbedding
  obtain ⟨p, hp, hp'⟩ := he.exists_measurable_extend
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd) :
      Measurable (fun y : Angle × Ioi (0 : ℝ) => (y.1, y.2.val))) (fun _ => nonempty_of_isProbabilityMeasure angularLaw)
  refine ⟨p, hp, ?_⟩
  filter_upwards [angular_ae] with y hy
  have hy' : 0 < y.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
  have h := congrFun hp' (y.1, ⟨y.2, hy'⟩)
  simp only [Function.comp_apply, e, homeomorphUnitSphereProd_symm_apply_coe] at h
  exact h

private theorem integral_pair_map (H : Eucl → Eucl → ℂ) (hH : Measurable (Function.uncurry H)) :
    (∫ y, ∫ x, H x y ∂radialLaw ∂radialLaw) =
      ∫ y, ∫ x, H (radial x) (radial y) ∂angularLaw ∂angularLaw := by
  have hi := hH.stronglyMeasurable.integral_prod_left (μ := radialLaw)
  refine (integral_map (μ := angularLaw) radial_continuous.measurable.aemeasurable
    hi.aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => integral_map radial_continuous.measurable.aemeasurable
    (hH.comp (measurable_id.prodMk (measurable_const (a := radial y)))).aestronglyMeasurable

private theorem radial_pair (t : ℝ) (f g : Angle × ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (p : Eucl → Angle × ℝ) (hp : Measurable p)
    (hinv : ∀ᵐ y ∂angularLaw, p (radial y) = y) :
    (∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      f x * g y ∂angularLaw ∂angularLaw) =
    ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) *
      f (p x) * g (p y) ∂radialLaw ∂radialLaw := by
  have hK : Continuous (fun x : Eucl × Eucl =>
      Complex.exp (2 * Real.pi * Complex.I * t * ⟪x.1, x.2⟫)) := by fun_prop
  rw [integral_pair_map (fun x y => Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) *
    f (p x) * g (p y)) ((hK.measurable.mul ((hf.comp hp).comp measurable_fst)).mul
    ((hg.comp hp).comp measurable_snd))]
  apply integral_congr_ae
  filter_upwards [hinv, angular_ae] with y hy hy'
  apply integral_congr_ae
  filter_upwards [hinv, angular_ae] with x hx hx'
  rw [pointOf_eq hx', pointOf_eq hy', hx, hy, real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem weight_bounds {F : Eucl → ℂ} (hF : Measurable F) (h : ∀ x, ‖F x‖ ≤ 1) :
    MemLp F 2 radialLaw ∧ lpNorm F 2 radialLaw ≤ 1 := by
  refine ⟨MemLp.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall h), ?_⟩
  refine (lpNorm_mono_real (memLp_const (1 : ℝ)) h).trans_eq ?_
  simp [lpNorm_const (by norm_num : (2 : ENNReal) ≠ 0) (NeZero.ne radialLaw)]

/-- Uniform oscillatory decay for arbitrary bounded measurable angular
weights. For frequencies of absolute value at most one we use the
probability estimate. Above one we use normalized shell Plancherel. -/
theorem real_decay_l2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f g : Angle × ℝ → ℂ), Measurable f → Measurable g →
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
        f x * g y ∂angularLaw ∂angularLaw‖ ≤ C * (1 + ‖t‖) ^ (-(d : ℝ) / 2) *
          Real.sqrt (∫ x, ‖f x‖^2 ∂angularLaw) := by
  let M := max 1 (volume.real domain)⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let e : ℝ := -(d : ℝ) / 2
  have he : e ≤ 0 := by unfold e; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  refine ⟨M / (2 : ℝ) ^ e, by positivity, ?_⟩
  intro t f g hf hg h₁ h₂
  obtain ⟨p, hp, hinv⟩ := polar_inverse
  obtain ⟨hF, _⟩ := weight_bounds (hf.comp hp) (fun x => h₁ (p x))
  obtain ⟨hG, hG'⟩ := weight_bounds (hg.comp hp) (fun x => h₂ (p x))
  have hsq : (∫ x, ‖(f ∘ p) x‖^2 ∂radialLaw) = ∫ x, ‖f x‖^2 ∂angularLaw := by
    rw [radialLaw,integral_map radial_continuous.measurable.aemeasurable
      (((hf.comp hp).norm.pow_const (2:ℕ)).aestronglyMeasurable)]
    exact integral_congr_ae (hinv.mono fun x hx => by simp only [Function.comp_apply,hx])
  have hnorm : lpNorm (f ∘ p) 2 radialLaw = Real.sqrt (∫ x, ‖f x‖^2 ∂angularLaw) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp)
      hF.aestronglyMeasurable, Real.sqrt_eq_rpow,← hsq]
    simp only [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num,Real.rpow_two,one_div]
  rw [radial_pair t f g hf hg p hp hinv, Real.norm_eq_abs, ← hnorm]
  have hs : 0 < (1 + |t|) / 2 := by positivity
  have hc : M / (2 : ℝ) ^ e * (1 + |t|) ^ e = M * ((1 + |t|) / 2) ^ e := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    ring
  rw [hc]
  rcases le_or_gt |t| 1 with ht | ht
  · refine (bilinear_probability t hF hG).trans ?_
    have hpow : 1 ≤ ((1 + |t|) / 2) ^ e := by
      simpa using Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ 1) he
    rw [mul_comm _ (lpNorm (f ∘ p) 2 radialLaw)]
    exact mul_le_mul_of_nonneg_left ((hG'.trans hpow).trans
      (le_mul_of_one_le_left (by positivity) hM)) lpNorm_nonneg
  · have ht' : t ≠ 0 := abs_pos.mp (zero_lt_one.trans ht)
    have h := bilinear_plancherel_normalized ht' domain_measurable domain_pos
      domain_finite radialLaw_eq hF hG
    refine h.trans ?_
    have hpow := Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ |t|) he
    have h₃ : 0 ≤ (volume.real domain)⁻¹ * |t| ^ e := by positivity
    exact (mul_le_of_le_one_right (mul_nonneg h₃ lpNorm_nonneg) hG').trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) hpow (by positivity) hM'.le) lpNorm_nonneg)

/-- The bounded-weight instance needed for single-character inversion. -/
theorem real_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f g : Angle × ℝ → ℂ), Measurable f → Measurable g →
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
        f x * g y ∂angularLaw ∂angularLaw‖ ≤ C * (1 + ‖t‖) ^ (-(d : ℝ) / 2) := by
  obtain ⟨C,hC,h⟩ := real_decay_l2
  refine ⟨C,hC,fun t f g hf hg h₁ h₂ => (h t f g hf hg h₁ h₂).trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.sqrt_le_iff,one_pow]
  refine ⟨zero_le_one,?_⟩
  apply (le_abs_self _).trans
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := angularLaw)
    (f := fun x => ‖f x‖^2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (h₁ x))

end FiniteBorsuk.RealSharp.System
end

/-!
# Pulling back a marked pair integral

Selecting both marks restricts the product law to the product of the
selected measures. Relative to the unmarked marginals its density is
the product of the two selection densities.
-/

noncomputable section

open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas

def wave (z : Param) (x y : Ambient) : ℂ :=
  z.1.val (x.2 ⬝ᵥ y.2) *
    Complex.exp (2 * Real.pi * Complex.I * z.2 * (realPart x ⬝ᵥ realPart y : ℝ))

theorem wave_continuous (z : Param) : Continuous (Function.uncurry (wave z)) :=
  ((frequency_continuous z.1).comp (continuous_fst.snd.dotProduct continuous_snd.snd)).mul
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_realPart.comp continuous_fst).dotProduct
        (continuous_realPart.comp continuous_snd)))))

theorem wave_norm (z : Param) (x y : Ambient) : ‖wave z x y‖ = 1 := by
  simp [wave, frequency_norm, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

def signal (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (x y : Ambient) : ℂ :=
  wave z x y * (density P x : ℂ) * (density P y : ℂ)

theorem signal_measurable (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    Measurable (Function.uncurry (signal P z)) := by
  have h := Complex.continuous_ofReal.measurable.comp (density_measurable P)
  exact ((wave_continuous z).measurable.mul (h.comp measurable_fst)).mul (h.comp measurable_snd)

theorem signal_bound (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (x y : Ambient) :
    ‖signal P z x y‖ ≤ 1 := by
  rw [signal, norm_mul, norm_mul, wave_norm, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (density_bounds P x).1, Real.norm_of_nonneg (density_bounds P y).1]
  exact (mul_le_of_le_one_right (density_bounds P x).1 (density_bounds P y).2).trans
    (density_bounds P x).2

/-- The clipped density gives exactly the selected law on all measurable sets. -/
private theorem selected_density {Y : Type*} [MeasurableSpace Y]
    (P : ProbabilityMeasure (Y × Bool)) :
    (P.map Prod.fst : Measure Y).withDensity
      (fun y => ENNReal.ofReal (density P y)) = selected P := by
  refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le (selected_le P)))
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le (selected_le P)] with y hy
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ (1 : ENNReal) from hy)
  rw [ENNReal.toReal_one] at hb
  rw [density, min_eq_left hb, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hy

private theorem selected_product (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)) =
      ∫ p, signal P z p.1 p.2
        ∂(P.map Prod.fst : Measure Ambient).prod (P.map Prod.fst : Measure Ambient) := by
  let f (x : Ambient) := ENNReal.ofReal (density P x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (density_measurable P)
  have hm : Measurable (fun p : Ambient × Ambient => f p.1 * f p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [← selected_density P, prod_withDensity hf hf,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_bounds P _).1,
    Complex.real_smul, Complex.ofReal_mul, signal]
  ring

private theorem pair_wave (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) :
    pair (realKernel scale) P z =
      scale^2 * (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)).re := by
  let B := {a : Ambient × Bool | a.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have hp : MeasurePreserving Prod.fst ((P : Measure (Ambient × Bool)).restrict B)
      (selected P) := ⟨measurable_fst, rfl⟩
  have hpp := hp.prod hp
  rw [Measure.prod_restrict] at hpp
  let W := Function.uncurry (wave z)
  have hi : Integrable W ((selected P).prod (selected P)) :=
    Integrable.of_bound (wave_continuous z).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (wave_norm z p.1 p.2).le)
  have hr : (∫ p, (W p).re ∂(selected P).prod (selected P)) =
      (∫ p, wave z p.1 p.2 ∂(selected P).prod (selected P)).re := integral_re hi
  have hm : Measurable (fun p => (W p).re) :=
    Complex.continuous_re.measurable.comp (wave_continuous z).measurable
  rw [← hr, ← hpp.map_eq, integral_map hpp.measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_const_mul, ← integral_indicator (hb.prod hb)]
  unfold pair
  apply integral_congr_ae
  filter_upwards with p
  change entry scale realPart Prod.snd z p.1 p.2 = _
  simp only [Set.indicator_apply, Set.mem_prod, B, Set.mem_ofPred_eq, entry,
    Prod.map_fst, Prod.map_snd, W, Function.uncurry, wave]

/-- Pull back the pair kernel along any parametrization with the required marginal. -/
theorem pair_pullback (P : ProbabilityMeasure (Ambient × Bool)) (z : Param)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Ambient} (hp : MeasurePreserving π μ (P.map Prod.fst : Measure Ambient)) :
    pair (realKernel scale) P z =
      scale^2 * (∫ p, signal P z (π p.1) (π p.2) ∂μ.prod μ).re := by
  have h := hp.prod hp
  rw [pair_wave, selected_product, ← h.map_eq,
    integral_map (f := fun p : Ambient × Ambient => signal P z p.1 p.2)
      h.measurable.aemeasurable (signal_measurable P z).aestronglyMeasurable]
  rfl

end FiniteBorsuk.RealSharp.System
end

/-!
# A uniform bound for marked laws at every congruence level

Fix the noise in the two copies of the congruence chart. It only translates
the arguments of the character, and the character estimate is uniform
in both translations. Integrating in the arithmetic variable first gives a row of small
mean-square norm. Real Plancherel then supplies multiplicative decay.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas integralBorel

local instance finite_angular : SFinite angularLaw := by
  unfold angularLaw
  infer_instance

def markWeight (P : ProbabilityMeasure (Ambient × Bool)) (x : Ambient) : ℂ := density P x

theorem markWeight_measurable (P : ProbabilityMeasure (Ambient × Bool)) :
    Measurable (markWeight P) :=
  Complex.continuous_ofReal.measurable.comp (density_measurable P)

theorem markWeight_norm (P : ProbabilityMeasure (Ambient × Bool)) (x : Ambient) :
    ‖markWeight P x‖ ≤ 1 := by
  rw [markWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_bounds P x).1]
  exact (density_bounds P x).2

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

abbrev LiftDomain := (A.Params × IntegralSpace) × Angle × ℝ

def withNoise (noise : ℕ) (x : A.LiftDomain) : Ambient :=
  ((A.chartPoint (x.1.1,x.2)).1, A.chartVector x.1.1 + (noise : IntegralSpace) * x.1.2)

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem noise_continuous (noise : ℕ) : Continuous (A.withNoise noise) :=
  (A.continuous_chartPoint.comp (continuous_fst.fst.prodMk continuous_snd)).fst.prodMk
    ((A.continuous_chartVector.comp continuous_fst.fst).add
      (continuous_const.mul continuous_fst.snd))

def noiseLaw : Measure A.LiftDomain := (A.law.prod uniformIntegral).prod angularLaw

instance : IsProbabilityMeasure A.noiseLaw := by unfold noiseLaw; infer_instance

theorem withNoise_law (ν : ProbabilityMeasure Ambient)
    (hν : ν = A.target (radii (d-1)) ∨ ∃ j, ν = A.level (radii (d-1)) j) :
    ∃ noise : ℕ, MeasurePreserving (A.withNoise noise) A.noiseLaw (ν : Measure Ambient) := by
  rcases hν with rfl | ⟨j,rfl⟩
  · have he : A.withNoise 0 = A.chartPoint ∘ Prod.map Prod.fst id := by
      funext x
      simp only [withNoise, Nat.cast_zero, zero_mul, add_zero]
      rfl
    refine ⟨0, ?_⟩
    rw [he]
    exact (A.chart_preserving (radii (d-1))).comp
      ((measurePreserving_fst (μ := A.law) (ν := uniformIntegral)).prod
        (MeasurePreserving.id angularLaw))
  · have hl : MeasurePreserving (A.liftPoint j) ((A.polarLaw (radii (d-1))).prod uniformIntegral)
        (A.level (radii (d-1)) j : Measure Ambient) :=
      ⟨(A.continuous_liftPoint _).measurable, rfl⟩
    exact ⟨modulus j, hl.comp (swap_last A.law uniformIntegral angularLaw)⟩

def oscillation (P : ProbabilityMeasure (Ambient × Bool)) (noise : ℕ) (z : Param) : ℂ :=
  ∫ p, signal P z (A.withNoise noise p.1) (A.withNoise noise p.2) ∂A.noiseLaw.prod A.noiseLaw

private theorem measured_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Y → Y → ℂ) (hf : Measurable (Function.uncurry f))
    (v : X → Y) (hv : Measurable v) :
    Measurable (fun p : X × X => f (v p.1) (v p.2)) :=
  hf.comp ((hv.comp measurable_fst).prodMk (hv.comp measurable_snd))

private theorem measured_signal {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X → Ambient)
    (hv : Measurable v) :
    Measurable (fun p : X × X => signal P z (v p.1) (v p.2)) :=
  measured_pair (signal P z) (signal_measurable P z) v hv

private theorem split_signal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X × Y → Ambient)
    (hv : Measurable v) (B : ℝ)
    (h : ∀ b c, ‖∫ y, ∫ x, signal P z (v (b,x)) (v (c,y)) ∂ν ∂ν‖ ≤ B) :
    ‖∫ p, signal P z (v p.1) (v p.2) ∂(μ.prod ν).prod (μ.prod ν)‖ ≤ B :=
  split_bound μ ν (fun p => signal P z (v p.1) (v p.2)) (measured_signal P z v hv)
    (fun p => signal_bound P z (v p.1) (v p.2)) B (fun p => h p.1 p.2)

private theorem reverse_signal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : Y → X} (hr : MeasurePreserving r ν μ)
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X → Ambient)
    (hv : Measurable v) :
    (∫ p, signal P z (v p.1) (v p.2) ∂μ.prod μ) =
      ∫ p, signal P z (v (r p.1)) (v (r p.2)) ∂ν.prod ν :=
  (integro_swap (hr.prod hr) (measured_signal P z v hv)).symm

private theorem mark_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure (Ambient × Bool)) (v : X × Y → Ambient)
    (hv : Measurable v) (b : X) : Measurable (fun x => markWeight P (v (b,x))) :=
  (markWeight_measurable P).comp (hv.comp (measurable_const.prodMk measurable_id))

/-- Recover the same integrable majorant as the order-nine argument,
now using the product estimate rather than interpolation. -/
private theorem product_estimate {C : ℝ} (hc : 0 < C) (z : Param) :
    C * (1 + ‖z.2‖) ^ (-(d:ℝ)/2) * Real.sqrt ((4 / (denominator z.1 : ℝ)) ^ (d-2)) ≤
      mixedBound (C * Real.sqrt (4 ^ (d-2))) z := by
  have hq : (1:ℝ) ≤ denominator z.1 := by exact_mod_cast denominator_pos z.1
  have ht : (1:ℝ) ≤ 1 + ‖z.2‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hd : (7:ℝ) ≤ d := by exact_mod_cast d_ge
  have hk : (5:ℝ) ≤ ((d-2 : ℕ) : ℝ) := by
    exact_mod_cast (show 5 ≤ d-2 by have := d_ge; omega)
  have he : Real.sqrt ((4 / (denominator z.1 : ℝ)) ^ (d-2)) =
      Real.sqrt (4 ^ (d-2)) * (denominator z.1 : ℝ)^(-((d-2 : ℕ) : ℝ)/2) := by
    have hs : Real.sqrt ((denominator z.1 : ℝ) ^ (d-2)) =
        (denominator z.1 : ℝ) ^ (((d-2 : ℕ) : ℝ)/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity)]
      congr 1
      ring
    rw [div_pow,Real.sqrt_div (by positivity),hs,neg_div,Real.rpow_neg (by positivity),
      div_eq_mul_inv]
  have ht' := Real.rpow_le_rpow_of_exponent_le ht
    (show -(d:ℝ)/2 ≤ -(3:ℝ)/2 by linarith)
  have hq' := Real.rpow_le_rpow_of_exponent_le hq
    (show -((d-2 : ℕ) : ℝ)/2 ≤ -(7:ℝ)/3 by linarith)
  rw [he, mixedBound]
  calc
    _ = C * Real.sqrt (4 ^ (d-2)) * ((denominator z.1 : ℝ)^(-((d-2 : ℕ) : ℝ)/2) *
      (1 + ‖z.2‖)^(-(d:ℝ)/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hq' ht' (by positivity) (by positivity))
      (by positivity)

abbrev NoiseDomain := IntegralSpace × A.Params × Angle × ℝ

def rearrange (p : A.NoiseDomain) : A.LiftDomain := ((p.2.1,p.1),p.2.2)

theorem rearrange_preserving : MeasurePreserving A.rearrange
    (uniformIntegral.prod (A.law.prod angularLaw)) A.noiseLaw := by
  have hs : MeasurePreserving Prod.swap (uniformIntegral.prod A.law)
      (A.law.prod uniformIntegral) := Measure.measurePreserving_swap
  exact (hs.prod (MeasurePreserving.id angularLaw)).comp
    ((measurePreserving_prodAssoc uniformIntegral A.law angularLaw).symm MeasurableEquiv.prodAssoc)

/-- The estimate is uniform in every modulus, including the noiseless
case, because the offsets only occur in the arithmetic character. -/
theorem joint_control :
    ∃ C : ℝ, ∀ P : ProbabilityMeasure (Ambient × Bool), ∀ noise z,
      ‖A.oscillation P noise z‖ ≤ mixedBound C z := by
  obtain ⟨C,hC,hreal⟩ := real_decay_l2
  refine ⟨C * Real.sqrt (4 ^ (d-2)),?_⟩
  intro P noise z
  have hm := (A.noise_continuous noise).measurable
  have hp := A.rearrange_preserving
  let v := A.withNoise noise ∘ A.rearrange
  have hv : Measurable v := hm.comp hp.measurable
  unfold oscillation
  rw [reverse_signal hp P z (A.withNoise noise) hm]
  refine split_signal uniformIntegral (A.law.prod angularLaw) P z v hv _ ?_
  intro u w
  let p := (noise : IntegralSpace) * u
  let q := (noise : IntegralSpace) * w
  let K (b c : A.Params) := z.1.val ((A.chartVector b+p) ⬝ᵥ (A.chartVector c+q))
  let R (x y : Angle × ℝ) :=
    Complex.exp (2 * Real.pi * Complex.I * z.2 * (pointOf x ⬝ᵥ pointOf y : ℝ))
  let W (r : IntegralSpace) (x : A.Params × Angle × ℝ) := markWeight P (v (r,x))
  have hK : Measurable (Function.uncurry K) :=
    ((frequency_continuous z.1).comp
      (((A.continuous_chartVector.comp continuous_fst).add continuous_const).dotProduct
        ((A.continuous_chartVector.comp continuous_snd).add continuous_const))).measurable
  have hR : Measurable (Function.uncurry R) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((pointOf_continuous.comp continuous_fst).dotProduct
        (pointOf_continuous.comp continuous_snd))))).measurable
  have hW (r : IntegralSpace) : Measurable (W r) := mark_measurable P v hv r
  have hR₁ (x y) : ‖R x y‖ ≤ 1 := by
    simp [R, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hK₁ (b c) : ‖K b c‖ ≤ 1 := (frequency_norm _ _).le
  have hW₁ (r x) : ‖W r x‖ ≤ 1 := markWeight_norm _ _
  refine le_trans ?_ (product_estimate hC z)
  exact tensor_bound A.law angularLaw K R (W u) (W w) hK hR (hW u) (hW w)
    hK₁ hR₁ (hW₁ u) (hW₁ w) (by positivity)
    (fun f hf hf₁ => (A.arithmetic_decay_shift z.1 (A.annihilator_measurable z.1)
      p q f hf hf₁).trans (A.annihilator_mass z.1))
    (hreal z.2)

theorem major_proved : A.Major := by
  obtain ⟨C,h⟩ := A.joint_control
  refine ⟨scale^2 * C, ?_⟩
  intro ν hν P hP
  obtain ⟨noise,hn⟩ := A.withNoise_law ν hν
  have hp : MeasurePreserving (A.withNoise noise) A.noiseLaw (P.map Prod.fst : Measure Ambient) :=
    hP.symm ▸ hn
  filter_upwards with z
  rw [pair_pullback P z hp, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  rw [mixedBound, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h P noise z)) (sq_nonneg _)

end FiniteBorsuk.RealSharp.System
end
