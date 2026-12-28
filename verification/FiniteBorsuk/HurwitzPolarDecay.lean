module

public import FiniteBorsuk.HurwitzPolarWave
public import FiniteBorsuk.HurwitzProjection

/-!
# Integrable majorant for real incidence moments

The map from polar coordinates to the shell has a measurable inverse
on a set of full measure. Thus both bounded measurable marks can be
transported to the Euclidean annulus before applying Plancherel.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set WithLp
open FiniteBorsuk.RealTransfer.System (radii_ae)
open scoped Quaternion RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

def polarPoint (x : Polar) : E := unbox (toCube (fromPolar x))

theorem continuous_polarPoint : Continuous polarPoint :=
  continuous_unbox.comp (continuous_toCube.comp continuous_fromPolar)

theorem polarPoint_preserving :
    MeasurePreserving polarPoint (polarLaw : Measure Polar) annulusLaw := by
  have hm := continuous_polarPoint.measurable
  have : IsProbabilityMeasure ((polarLaw : Measure Polar).map polarPoint) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro g
  rw [integral_map hm.aemeasurable g.continuous.aestronglyMeasurable,
    integral_annulus _ g.continuous]
  exact (polar_shell (fun x => g (unbox (toCube x)))
    (g.continuous.comp (continuous_unbox.comp continuous_toCube))).symm

lemma polarPoint_eq {x : Polar} (hx : x.2 ∈ Icc (1/2:ℝ) 1) :
    polarPoint x = x.2 • x.1.val := by
  have h : fromPolar x ∈ shell := by
    rw [shell_iff]
    change ‖x.2 • x.1.val‖ ∈ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hx.1),
      mem_sphere_zero_iff_norm.mp x.1.prop,mul_one]
    exact hx
  ext i
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1:ℝ) ≤ 1)
    (abs_le.mp (shell_bound h i)))

theorem polarPoint_inverse :
    ∃ p : E → Polar, Measurable p ∧
      ∀ᵐ x ∂(polarLaw : Measure Polar), p (polarPoint x) = x := by
  let e := (Subtype.val : ({0}ᶜ : Set E) → E) ∘ (homeomorphUnitSphereProd E).symm
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
      (homeomorphUnitSphereProd E).symm.measurableEmbedding
  obtain ⟨p,hp,hp'⟩ := he.exists_measurable_extend
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd) :
      Measurable (fun y : S × Ioi (0 : ℝ) => (y.1,y.2.val)))
      (fun _ => nonempty_of_isProbabilityMeasure (polarLaw : Measure Polar))
  refine ⟨p,hp,?_⟩
  have ht : ∀ᵐ x ∂(polarLaw : Measure Polar), x.2 ∈ Icc (1/2:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (radii_ae 19)
  filter_upwards [ht] with x hx
  have hpos : 0 < x.2 := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1
  have h := congrFun hp' (x.1,⟨x.2,hpos⟩)
  simp only [Function.comp_apply,e,homeomorphUnitSphereProd_symm_apply_coe] at h
  rw [polarPoint_eq hx]
  exact h

private theorem weight_bounds {f : E → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    MemLp f 2 annulusLaw ∧ lpNorm f 2 annulusLaw ≤ 1 := by
  refine ⟨MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb),?_⟩
  refine (lpNorm_mono_real (memLp_const (1:ℝ)) hb).trans_eq ?_
  simp [lpNorm_const (by norm_num : (2:ℝ≥0∞) ≠ 0) (NeZero.ne annulusLaw)]

private theorem continuous_realWave (t : Arch) :
    Continuous (fun p : E × E => realWave t p.1 p.2) := by
  have hc : Continuous block := continuous_pi fun i =>
    Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))
  exact wave_continuous continuous_const (hc.comp continuous_fst) (hc.comp continuous_snd)

theorem polar_decay (f g : Polar → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) (t : Arch) :
    ‖polarMoment f g t‖ ≤ realConstant * decay t := by
  obtain ⟨p,hp,hinv⟩ := polarPoint_inverse
  let F (x : E) := (f (p x) : ℂ)
  let G (y : E) := (g (p y) : ℂ)
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp (hf.comp hp)
  have hG : Measurable G := Complex.continuous_ofReal.measurable.comp (hg.comp hp)
  have hF' (x : E) : ‖F x‖ ≤ 1 := by simpa [F] using hfb (p x)
  have hG' (x : E) : ‖G x‖ ≤ 1 := by simpa [G] using hgb (p x)
  let H (z : E × E) := realWave t z.1 z.2 * F z.1 * G z.2
  have hm : Measurable H :=
    ((continuous_realWave t).measurable.mul (hF.comp measurable_fst)).mul (hG.comp measurable_snd)
  have hi : Integrable H (annulusLaw.prod annulusLaw) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro z
    have he : ‖realWave t z.1 z.2‖ = 1 := by simp [realWave,phase,Complex.norm_exp]
    unfold H
    rw [norm_mul,norm_mul,he,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hG' _)).trans (hF' _)
  have hmp := polarPoint_preserving.prod polarPoint_preserving
  have he : polarMoment f g t = ∫ z, H z ∂annulusLaw.prod annulusLaw := by
    rw [← hmp.map_eq,integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hinv,
      Measure.quasiMeasurePreserving_snd.ae hinv] with z hx hy
    simp only [H,F,G,Prod.map_fst,Prod.map_snd,hx,hy]
    rfl
  obtain ⟨hfi,hfl⟩ := weight_bounds hF hF'
  obtain ⟨hgi,hgl⟩ := weight_bounds hG hG'
  rw [he,integral_prod_symm _ hi]
  refine (real_bound t F G hfi hgi).trans ?_
  have hd : 0 ≤ realConstant * decay t :=
    mul_nonneg realConstant_pos.le (by unfold decay; positivity)
  exact (mul_le_of_le_one_right (mul_nonneg hd lpNorm_nonneg) hgl).trans
    (mul_le_of_le_one_right hd hfl)

/-- One integrable majorant works for every pair of bounded marks. -/
theorem polar_bound : ∃ M : Arch → ℝ, Integrable M ∧ ∀ (f g : Polar → ℝ),
    Measurable f → Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      ∀ t, ‖polarMoment f g t‖ ≤ M t :=
  ⟨fun t => realConstant * decay t,(arch_integrable (n := 5) le_rfl).const_mul realConstant,
    polar_decay⟩

end FiniteBorsuk.Hurwitz.Lattice
