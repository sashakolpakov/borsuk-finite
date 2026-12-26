import FiniteBorsuk.RealPolar
import FiniteBorsuk.Plancherel

/-!
# Archimedean decay for angular and radial probabilities

The polar law maps to normalized Lebesgue measure on the Euclidean shell.
Positive radii allow the two bounded measurable weights to be transported
back to Euclidean space without changing their values almost everywhere.
-/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification.Spherical
open FiniteBorsuk.RealCap
open scoped Classical RealInnerProductSpace

namespace FiniteBorsuk.RealTransfer.System

def angularLaw : Measure (S × ℝ) :=
  (probability (volume : Measure E)).prod (radii 8 : Measure ℝ)

instance : IsProbabilityMeasure angularLaw := by
  unfold angularLaw
  infer_instance

def pointOf (y : S × ℝ) : Fin 9 → ℝ :=
  fun i => (Set.projIcc (-1) 1 (by norm_num) (y.2 * y.1.val i)).val

theorem pointOf_continuous : Continuous pointOf := by
  refine continuous_pi fun i => continuous_subtype_val.comp (continuous_projIcc.comp ?_)
  exact continuous_snd.mul ((PiLp.continuous_apply 2 _ i).comp
    (continuous_subtype_val.comp continuous_fst))

def radial (y : S × ℝ) : E := y.2 • y.1.val

private theorem radial_continuous : Continuous radial :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

private def domain : Set E := (ofLp : E → Fin 9 → ℝ) ⁻¹' shell

private theorem domain_measurable : MeasurableSet domain :=
  (PiLp.volume_preserving_ofLp (Fin 9)).measurable shell_measurable

private theorem domain_volume : volume domain = volume shell :=
  (PiLp.volume_preserving_ofLp (Fin 9)).measure_preimage shell_measurable.nullMeasurableSet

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
  have hr := (PiLp.volume_preserving_ofLp (Fin 9)).restrict_preimage shell_measurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have h := polar_shell (fun x => F (toLp 2 x))
    (F.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 9 => ℝ)))
  rw [← hr.integral_comp (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)).symm.measurableEmbedding,
    div_eq_inv_mul] at h
  rw [radialLaw, integral_map radial_continuous.measurable.aemeasurable
    F.continuous.aestronglyMeasurable, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, domain_volume]
  exact h.symm

theorem angular_ae :
    ∀ᵐ y ∂angularLaw, y.2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (radii_ae 8)

theorem pointOf_eq {y : S × ℝ} (hy : y.2 ∈ Set.Icc (1 / 2 : ℝ) 1) :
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
    ∃ p : E → S × ℝ, Measurable p ∧ ∀ᵐ y ∂angularLaw, p (radial y) = y := by
  let e := (Subtype.val : ({0}ᶜ : Set E) → E) ∘ (homeomorphUnitSphereProd E).symm
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
      (homeomorphUnitSphereProd E).symm.measurableEmbedding
  obtain ⟨p, hp, hp'⟩ := he.exists_measurable_extend
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd) :
      Measurable (fun y : S × Ioi (0 : ℝ) => (y.1, y.2.val))) (fun _ => nonempty_of_isProbabilityMeasure angularLaw)
  refine ⟨p, hp, ?_⟩
  filter_upwards [angular_ae] with y hy
  have hy' : 0 < y.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
  have h := congrFun hp' (y.1, ⟨y.2, hy'⟩)
  simp only [Function.comp_apply, e, homeomorphUnitSphereProd_symm_apply_coe] at h
  exact h

private theorem integral_pair_map (H : E → E → ℂ) (hH : Measurable (Function.uncurry H)) :
    (∫ y, ∫ x, H x y ∂radialLaw ∂radialLaw) =
      ∫ y, ∫ x, H (radial x) (radial y) ∂angularLaw ∂angularLaw := by
  have hi := hH.stronglyMeasurable.integral_prod_left (μ := radialLaw)
  refine (integral_map (μ := angularLaw) radial_continuous.measurable.aemeasurable
    hi.aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => integral_map radial_continuous.measurable.aemeasurable
    (hH.comp (measurable_id.prodMk (measurable_const (a := radial y)))).aestronglyMeasurable

private theorem radial_pair (t : ℝ) (f g : S × ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (p : E → S × ℝ) (hp : Measurable p)
    (hinv : ∀ᵐ y ∂angularLaw, p (radial y) = y) :
    (∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      f x * g y ∂angularLaw ∂angularLaw) =
    ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) *
      f (p x) * g (p y) ∂radialLaw ∂radialLaw := by
  have hK : Continuous (fun x : E × E =>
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

private theorem weight_bounds {F : E → ℂ} (hF : Measurable F) (h : ∀ x, ‖F x‖ ≤ 1) :
    MemLp F 2 radialLaw ∧ lpNorm F 2 radialLaw ≤ 1 := by
  refine ⟨MemLp.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall h), ?_⟩
  refine (lpNorm_mono_real (memLp_const (1 : ℝ)) h).trans_eq ?_
  simp [lpNorm_const (by norm_num : (2 : ENNReal) ≠ 0) (NeZero.ne radialLaw)]

/-- Uniform oscillatory decay for arbitrary bounded measurable angular
weights. For frequencies of absolute value at most one we use the
probability estimate. Above one we use normalized shell Plancherel. -/
theorem real_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (f g : S × ℝ → ℂ), Measurable f → Measurable g →
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
        f x * g y ∂angularLaw ∂angularLaw‖ ≤ C * (1 + ‖t‖) ^ (-(9 : ℝ) / 2) := by
  let M := max 1 (volume.real domain)⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let e : ℝ := -(9 : ℝ) / 2
  have he : e ≤ 0 := by unfold e; norm_num
  refine ⟨M / (2 : ℝ) ^ e, by positivity, ?_⟩
  intro t f g hf hg h₁ h₂
  obtain ⟨p, hp, hinv⟩ := polar_inverse
  obtain ⟨hF, hF'⟩ := weight_bounds (hf.comp hp) (fun x => h₁ (p x))
  obtain ⟨hG, hG'⟩ := weight_bounds (hg.comp hp) (fun x => h₂ (p x))
  rw [radial_pair t f g hf hg p hp hinv, Real.norm_eq_abs]
  have hs : 0 < (1 + |t|) / 2 := by positivity
  have hc : M / (2 : ℝ) ^ e * (1 + |t|) ^ e = M * ((1 + |t|) / 2) ^ e := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    ring
  rw [hc]
  rcases le_or_gt |t| 1 with ht | ht
  · refine (bilinear_probability t hF hG).trans ?_
    have hpow : 1 ≤ ((1 + |t|) / 2) ^ e := by
      simpa using Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ 1) he
    exact mul_le_mul (hF'.trans hM) (hG'.trans hpow) lpNorm_nonneg hM'.le
  · have ht' : t ≠ 0 := abs_pos.mp (zero_lt_one.trans ht)
    have h := bilinear_plancherel_normalized ht' domain_measurable domain_pos
      domain_finite radialLaw_eq hF hG
    simp only [Nat.cast_ofNat] at h
    refine h.trans ?_
    have hpow := Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ |t|) he
    have h₃ : 0 ≤ (volume.real domain)⁻¹ * |t| ^ e := by positivity
    exact (mul_le_of_le_one_right (mul_nonneg h₃ lpNorm_nonneg) hG').trans
      ((mul_le_of_le_one_right h₃ hF').trans
        (mul_le_mul (le_max_right _ _) hpow (by positivity) hM'.le))

end FiniteBorsuk.RealTransfer.System
