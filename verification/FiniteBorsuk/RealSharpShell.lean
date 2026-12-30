import FiniteBorsuk.RealSharpTransfer

/-! The two real probabilities in the general transfer theorem.
The perpendicular law has bounded marginals relative to normalized
shell volume. This allows arbitrary square-integrable weights. -/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification ShadowVerification.Spherical
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.RealSharp.System.Shell
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System

variable [Dimension]

theorem radial_continuous : Continuous radial :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

def domain : Set Eucl := (ofLp : Eucl → Fin d → ℝ) ⁻¹' shell

theorem domain_measurable : MeasurableSet domain :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable shell_measurable

theorem domain_volume : volume domain = volume shell :=
  (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage shell_measurable.nullMeasurableSet

theorem domain_pos : volume domain ≠ 0 := by
  rw [domain_volume]
  exact (ENNReal.toReal_pos_iff.mp shell_vol).1.ne'

theorem domain_finite : volume domain ≠ ⊤ := by
  rw [domain_volume]
  exact shell_finite

def radialLaw := angularLaw.map radial

instance : IsProbabilityMeasure radialLaw :=
  (Measure.isProbabilityMeasure_map_iff radial_continuous.measurable.aemeasurable).mpr
    inferInstance

theorem radialLaw_eq :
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

theorem domain_iff (x : Eucl) : x ∈ domain ↔ ‖x‖ ∈ Icc (1/2:ℝ) 1 := by
  change ofLp x ∈ shell ↔ _
  rw [shell_iff,toLp_ofLp]

abbrev frameLaw := OrthogonalIncidence.measure (axis 0) (axis 1)
abbrev radiusLaw : Measure ℝ := radii (d-2)
abbrev law := frameLaw.prod (radiusLaw.prod radiusLaw)

def draw (p : (Angle × Angle) × ℝ × ℝ) : Eucl × Eucl :=
  (p.2.1 • p.1.1.val,p.2.2 • p.1.2.val)

theorem draw_continuous : Continuous draw :=
  (continuous_snd.fst.smul (continuous_subtype_val.comp continuous_fst.fst)).prodMk
    (continuous_snd.snd.smul (continuous_subtype_val.comp continuous_fst.snd))

def κ := law.map draw

instance : IsProbabilityMeasure κ :=
  (Measure.isProbabilityMeasure_map_iff draw_continuous.measurable.aemeasurable).mpr inferInstance

theorem κ_orthogonal : ∀ᵐ p ∂κ, ⟪p.1,p.2⟫ = 0 := by
  apply (ae_map_iff draw_continuous.measurable.aemeasurable
    (isClosed_eq (by fun_prop) continuous_const).measurableSet).mpr
  have ho : ∀ᵐ p ∂law, ⟪(p.1.1.val:Eucl), p.1.2.val⟫ = 0 :=
    Measure.quasiMeasurePreserving_fst.ae
      (OrthogonalIncidence.orthogonal_ae _ _ axes_orthogonal)
  filter_upwards [ho] with p hp
  simp only [draw,real_inner_smul_left,real_inner_smul_right,hp,mul_zero]

def cost (k : ℕ) := ENNReal.ofReal (2 * radiusMass (k+1) / radiusMass k)

omit [Dimension] in
theorem radii_bound (k : ℕ) :
    (radii k : Measure ℝ) ≤ cost k • (radii (k+1) : Measure ℝ) := by
  let D := volume.restrict (Icc (1/2:ℝ) 1)
  change D.withDensity (fun x => ENNReal.ofReal (x^k/radiusMass k)) ≤
    cost k • D.withDensity (fun x => ENNReal.ofReal (x^(k+1)/radiusMass (k+1)))
  rw [← withDensity_smul' (cost k) _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hk := radiusMass_pos k
  have hk' := radiusMass_pos (k+1)
  have hx' : 0 < x := by linarith [hx.1]
  simp only [Pi.smul_apply,smul_eq_mul,cost]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ]
  exact (le_mul_of_one_le_right (by positivity : 0 ≤ x^k / radiusMass k)
    (by linarith [hx.1] : 1 ≤ 2*x)).trans_eq (by field_simp)

theorem marginal_bound :
    ((probability (volume : Measure Eucl)).prod radiusLaw).map radial ≤
    cost (d-2) • radialLaw := by
  have h : radiusLaw ≤ cost (d-2) • (radii (d-1) : Measure ℝ) := by
    have he : d-1 = d-2+1 := by have := d_ge; omega
    rw [he]
    exact radii_bound (d-2)
  haveI : IsFiniteMeasure (cost (d-2) • (radii (d-1) : Measure ℝ)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hm := Measure.map_mono (Measure.prod_mono
    (le_refl (probability (volume : Measure Eucl))) h) radial_continuous.measurable
  rw [Measure.prod_smul_right,Measure.map_smul _ radial_continuous.measurable.aemeasurable] at hm
  exact hm

theorem first_bound : κ.map Prod.fst ≤ cost (d-2) • radialLaw := by
  rw [κ, Measure.map_map measurable_fst draw_continuous.measurable,
    show Prod.fst ∘ draw = radial ∘ Prod.map Prod.fst Prod.fst from rfl,
    ← Measure.map_map radial_continuous.measurable (measurable_fst.prodMap measurable_fst),
    ← Measure.map_prod_map _ _ measurable_fst measurable_fst,
    (OrthogonalIncidence.firstMarginal volume _ _).map_eq, Measure.map_fst_prod,measure_univ,one_smul]
  exact marginal_bound

theorem second_bound : κ.map Prod.snd ≤ cost (d-2) • radialLaw := by
  rw [κ, Measure.map_map measurable_snd draw_continuous.measurable,
    show Prod.snd ∘ draw = radial ∘ Prod.map Prod.snd Prod.snd from rfl,
    ← Measure.map_map radial_continuous.measurable (measurable_snd.prodMap measurable_snd),
    ← Measure.map_prod_map _ _ measurable_snd measurable_snd,
    (OrthogonalIncidence.secondMarginal volume _ _).map_eq, Measure.map_snd_prod,measure_univ,one_smul]
  exact marginal_bound

theorem incidence_integrable {f g : Eucl → ℂ} (hf : MemLp f 2 radialLaw)
    (hg : MemLp g 2 radialLaw) : Integrable (fun p => f p.1 * g p.2) κ :=
  ((hf.of_measure_le_smul ENNReal.ofReal_ne_top first_bound).comp_of_map
    measurable_fst.aemeasurable).integrable_mul
    ((hg.of_measure_le_smul ENNReal.ofReal_ne_top second_bound).comp_of_map
      measurable_snd.aemeasurable)

end FiniteBorsuk.RealSharp.System.Shell
