import FiniteBorsuk.RealSharpShell

/-! Real Fourier inversion on the normalized shell. Here the frequency
estimate is uniform in both L² norms, so that truncations need not have
a common pointwise bound. -/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification ShadowVerification.Spherical
open scoped Classical RealInnerProductSpace Topology
namespace FiniteBorsuk.RealSharp.System.Shell
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System

variable [Dimension]
abbrev PairSpace := Eucl × Eucl
abbrev μ₂ := radialLaw.prod radialLaw

def phase (t : ℝ) (p : PairSpace) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t * ⟪p.1,p.2⟫)

theorem phase_measurable : Measurable (Function.uncurry phase) := by
  unfold Function.uncurry phase; fun_prop

@[simp] theorem phase_norm (t : ℝ) (p : PairSpace) : ‖phase t p‖ = 1 := by
  rw [phase,Complex.norm_exp];simp

def transform (H : PairSpace → ℂ) (t : ℝ) := ∫ p, phase t p * H p ∂μ₂

def product (f g : Eucl → ℂ) (p : PairSpace) := f p.1 * g p.2

variable {H G : PairSpace → ℂ} {f g : Eucl → ℂ}

theorem transform_measurable (h : Measurable H) : Measurable (transform H) :=
  ((phase_measurable.mul (h.comp measurable_snd)).stronglyMeasurable.integral_prod_right
    (f := fun t p => phase t p * H p) (ν := μ₂)).measurable

theorem integrable_phase (h : Integrable H μ₂) (t : ℝ) :
    Integrable (fun p => phase t p * H p) μ₂ := by
  refine h.norm.mono' ((phase_measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      h.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by simp

theorem integrable_product (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw) :
    Integrable (product f g) μ₂ :=
  (hf.integrable (by norm_num)).mul_prod (hg.integrable (by norm_num))

theorem transform_eq (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw) (t : ℝ) :
    transform (product f g) t =
    ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y
      ∂radialLaw ∂radialLaw := by
  rw [transform,integral_prod_symm _ (integrable_phase (integrable_product hf hg) t)]
  simp only [phase,product,mul_assoc]

def bound (t : ℝ) : ℝ := (max 1 (volume.real domain)⁻¹ / 2^(-(d:ℝ)/2)) *
    (1 + ‖t‖)^(-(d:ℝ)/2)

theorem bound_nonneg (t : ℝ) : 0 ≤ bound t := by unfold bound; positivity

theorem bound_integrable : Integrable bound := by
  have hn : (Module.finrank ℝ ℝ : ℝ) < (d:ℝ)/2 := by
    have h : (7:ℝ) ≤ d := by exact_mod_cast d_ge
    simp; linarith
  unfold bound
  apply Integrable.const_mul
  simp_rw [neg_div]
  exact integrable_one_add_norm hn

theorem transform_bound (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw) (t : ℝ) :
    ‖transform (product f g) t‖ ≤ bound t * lpNorm f 2 radialLaw * lpNorm g 2 radialLaw := by
  let M := max 1 (volume.real domain)⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let e : ℝ := -(d : ℝ) / 2
  have he : e ≤ 0 := by
    unfold e
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hs : 0 < (1 + |t|) / 2 := by positivity
  have hc : bound t = M * ((1 + |t|) / 2) ^ e := by
    unfold bound
    rw [Real.norm_eq_abs,Real.div_rpow (by positivity) (by positivity)]
    change M / 2^e * (1 + |t|)^e = _
    ring
  rw [transform_eq hf hg,hc]
  rcases le_or_gt |t| 1 with ht | ht
  · refine (bilinear_probability t hf hg).trans ?_
    have hpow : 1 ≤ ((1 + |t|) / 2) ^ e := by
      simpa using Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ 1) he
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left lpNorm_nonneg
      (one_le_mul_of_one_le_of_one_le hM hpow)) lpNorm_nonneg
  · have ht' : t ≠ 0 := abs_pos.mp (zero_lt_one.trans ht)
    refine (bilinear_plancherel_normalized ht' domain_measurable domain_pos
      domain_finite radialLaw_eq hf hg).trans ?_
    have hpow := Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + |t|) / 2 ≤ |t|) he
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hpow (by positivity) hM'.le) lpNorm_nonneg) lpNorm_nonneg

theorem transform_integrable (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw)
    (mf : Measurable f) (mg : Measurable g) :
    Integrable (transform (product f g)) := by
  refine ((bound_integrable.mul_const (lpNorm f 2 radialLaw)).mul_const
    (lpNorm g 2 radialLaw)).mono' ?_ (Eventually.of_forall (transform_bound hf hg))
  exact (transform_measurable ((mf.comp measurable_fst).mul (mg.comp measurable_snd))).aestronglyMeasurable

structure Identity (H : PairSpace → ℂ) : Prop where
  volume : Integrable H μ₂
  incidence : Integrable H κ
  frequency : Integrable (transform H)
  eq : (scale : ℂ)^2 * (∫ t, transform H t) = ∫ p, H p ∂κ

theorem Identity.add (h : Identity H) (g : Identity G) :
    Identity (fun p => H p + G p) := by
  have he : transform (fun p => H p + G p) = fun t => transform H t + transform G t := by
    funext t
    simp only [transform,mul_add]
    rw [integral_add (integrable_phase h.volume t) (integrable_phase g.volume t)]
  refine ⟨h.volume.add g.volume,h.incidence.add g.incidence,he.symm ▸ h.frequency.add g.frequency,?_⟩
  rw [he,integral_add h.frequency g.frequency,mul_add,h.eq,g.eq,integral_add h.incidence g.incidence]

theorem Identity.smul (h : Identity H) (a : ℂ) : Identity (fun p => a * H p) := by
  have he : transform (fun p => a * H p) = fun t => a * transform H t := by
    funext t
    simp only [transform,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  refine ⟨h.volume.const_mul a,h.incidence.const_mul a,he.symm ▸ h.frequency.const_mul a,?_⟩
  rw [he,integral_const_mul,mul_left_comm,h.eq,integral_const_mul]

end FiniteBorsuk.RealSharp.System.Shell
