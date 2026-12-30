import FiniteBorsuk.RealSharpBounded

/-! The real incidence identity for arbitrary L² weights on the shell.
We truncate the two factors simultaneously. Domination in the frequency
variable uses the normalized Plancherel bound, independently of the
truncation radius. -/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification ShadowVerification.Spherical
open scoped Classical RealInnerProductSpace Topology
namespace FiniteBorsuk.RealSharp.System.Shell
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

def cut (f : Eucl → ℂ) (n : ℕ) : Eucl → ℂ := {x | ‖f x‖ ≤ (n:ℝ)}.indicator f

variable {f g : Eucl → ℂ}

theorem cut_bdd (hf : Measurable f) (n : ℕ) : Bdd (cut f n) := by
  refine ⟨hf.indicator (measurableSet_le hf.norm measurable_const),n,fun x => ?_⟩
  by_cases h : x ∈ {x | ‖f x‖ ≤ (n:ℝ)}
  · rw [cut,Set.indicator_of_mem h]; exact h
  · rw [cut,Set.indicator_of_notMem h,norm_zero]; positivity

theorem cut_norm (f : Eucl → ℂ) (n : ℕ) (x : Eucl) : ‖cut f n x‖ ≤ ‖f x‖ :=
  norm_indicator_le_norm_self _ _

theorem cut_lp (hf : MemLp f 2 radialLaw) (mf : Measurable f) (n : ℕ) :
    MemLp (cut f n) 2 radialLaw ∧ lpNorm (cut f n) 2 radialLaw ≤ lpNorm f 2 radialLaw :=
  ⟨hf.mono (cut_bdd mf n).1.aestronglyMeasurable (Eventually.of_forall (cut_norm f n)),
    (lpNorm_mono_real hf.norm (cut_norm f n)).trans_eq (lpNorm_norm hf.aestronglyMeasurable _)⟩

theorem cut_eventually (f : Eucl → ℂ) (x : Eucl) : ∀ᶠ n in atTop, cut f n x = f x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖f x‖)]
    with n hn
  exact Set.indicator_of_mem (show x ∈ {x | ‖f x‖ ≤ (n:ℝ)} from hn) f

theorem identity_measurable (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw)
    (mf : Measurable f) (mg : Measurable g) : Identity (product f g) := by
  let H := product f g
  let G (n : ℕ) := product (cut f n) (cut g n)
  have hn (n) : Identity (G n) := identity_bdd (cut_bdd mf n) (cut_bdd mg n)
  have hvol : Integrable H μ₂ := integrable_product hf hg
  have hinc : Integrable H κ := incidence_integrable hf hg
  have hev (p : PairSpace) : ∀ᶠ n in atTop, G n p = H p := by
    filter_upwards [cut_eventually f p.1,cut_eventually g p.2] with n hx hy
    simp only [G,H,product,hx,hy]
  have hb (n : ℕ) (p : PairSpace) : ‖G n p‖ ≤ ‖H p‖ := by
    simp only [G,H,product,norm_mul]
    exact mul_le_mul (cut_norm f n _) (cut_norm g n _) (norm_nonneg _) (norm_nonneg _)
  have h1 : Tendsto (fun n => ∫ p, G n p ∂κ) atTop (𝓝 (∫ p, H p ∂κ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => ‖H p‖)
      (fun n => (hn n).incidence.1) hinc.norm (fun n => Eventually.of_forall (hb n))
    exact Eventually.of_forall fun p => tendsto_const_nhds.congr' ((hev p).mono fun _ he => he.symm)
  have h2 (t : ℝ) : Tendsto (fun n => transform (G n) t) atTop (𝓝 (transform H t)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖H p‖)
      (fun n => (integrable_phase (hn n).volume t).1) hvol.norm ?_ ?_
    · exact fun n => Eventually.of_forall fun p => by simp [hb n p]
    · exact Eventually.of_forall fun p => tendsto_const_nhds.congr'
        ((hev p).mono fun n he => congrArg (phase t p * ·) he.symm)
  have h3 : Tendsto (fun n => ∫ t, transform (G n) t) atTop (𝓝 (∫ t, transform H t)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => bound t * lpNorm f 2 radialLaw * lpNorm g 2 radialLaw)
      (fun n => (hn n).frequency.1)
      ((bound_integrable.mul_const _).mul_const _) ?_ (Eventually.of_forall h2)
    · intro n
      obtain ⟨hu,hu'⟩ := cut_lp hf mf n
      obtain ⟨hv,hv'⟩ := cut_lp hg mg n
      exact Eventually.of_forall fun t => (transform_bound hu hv t).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hu' (bound_nonneg t)) hv' lpNorm_nonneg
          (mul_nonneg (bound_nonneg t) lpNorm_nonneg))
  exact ⟨hvol,hinc,transform_integrable hf hg mf mg,
    tendsto_nhds_unique ((h3.const_mul ((scale:ℂ)^2)).congr
      (fun n => (hn n).eq)) h1⟩

theorem identity (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw) :
    Identity (product f g) := by
  have h := identity_measurable (hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk) (hg.ae_eq hg.aestronglyMeasurable.ae_eq_mk)
    hf.aestronglyMeasurable.measurable_mk hg.aestronglyMeasurable.measurable_mk
  have hi : product f g =ᵐ[κ] product (hf.aestronglyMeasurable.mk f) (hg.aestronglyMeasurable.mk g) := by
    have h₁ : QuasiMeasurePreserving Prod.fst κ radialLaw :=
      ⟨measurable_fst, Measure.absolutelyContinuous_of_le_smul first_bound⟩
    have h₂ : QuasiMeasurePreserving Prod.snd κ radialLaw :=
      ⟨measurable_snd, Measure.absolutelyContinuous_of_le_smul second_bound⟩
    filter_upwards [h₁.ae hf.aestronglyMeasurable.ae_eq_mk,h₂.ae hg.aestronglyMeasurable.ae_eq_mk] with p hp hq
    exact congrArg₂ (· * ·) hp hq
  have he : transform (product f g) = transform (product (hf.aestronglyMeasurable.mk f) (hg.aestronglyMeasurable.mk g)) := by
    funext t
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.aestronglyMeasurable.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae hg.aestronglyMeasurable.ae_eq_mk] with p hp hq
    exact congrArg (phase t p * ·) (congrArg₂ (· * ·) hp hq)
  refine ⟨integrable_product hf hg,incidence_integrable hf hg,he.symm ▸ h.frequency,?_⟩
  rw [he,h.eq,integral_congr_ae hi]

/-- Lemma 'real'. The shell has uniform volume probability radialLaw
and the perpendicular pair is sampled by κ. The integral in the real
frequency is absolutely convergent. -/
theorem real_incidence (hf : MemLp f 2 radialLaw) (hg : MemLp g 2 radialLaw) :
    let I := fun t : ℝ =>
      ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) * f x * g y
        ∂radialLaw ∂radialLaw
    Integrable I ∧ (0 < (scale^2)⁻¹) ∧
    (∫ t, I t) = (((scale^2)⁻¹:ℝ):ℂ) * ∫ p, f p.1 * g p.2 ∂κ := by
  have h := identity hf hg
  dsimp only
  rw [← funext (transform_eq hf hg)]
  refine ⟨h.frequency,inv_pos.mpr (sq_pos_of_pos scale_pos),?_⟩
  rw [Complex.ofReal_inv,Complex.ofReal_pow,← show (scale:ℂ)^2 * (∫ t, transform (product f g) t) =
    ∫ p, f p.1 * g p.2 ∂κ from h.eq, inv_mul_cancel_left₀]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr scale_pos.ne')

end FiniteBorsuk.RealSharp.System.Shell
