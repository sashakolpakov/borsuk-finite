import FiniteBorsuk.HeightIncidenceLaw

/-!
# Fourier identity with complex weights

Bounded Borel weights are allowed, with no continuity requirement.
We first extend in one argument and then in the other. Every addition
under an integral has an absolute integrability estimate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Incidence
open HeightArc.Smooth

private theorem extend (P : (Space → ℂ) → Prop)
    (hreal : ∀ f : Space → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
      (∀ z ∉ shell, f z = 0) → P (fun z => f z))
    (hlin : ∀ f g, Test f → Test g → P f → P g →
      ∀ a b : ℂ, P (fun z => a * f z + b * g z))
    {f : Space → ℂ} (hf : Test f) : P f := by
  obtain ⟨C,hC⟩ := hf.bounded
  have hp : 0 < C+1 := by linarith [(norm_nonneg _).trans (hC 0)]
  let F (z : Space) := (f z).re / (C+1)
  let G (z : Space) := (f z).im / (C+1)
  have hF : Measurable F := (Complex.continuous_re.measurable.comp hf.measurable).div_const _
  have hG : Measurable G := (Complex.continuous_im.measurable.comp hf.measurable).div_const _
  have hF' (z) : |F z| ≤ 1 := by
    unfold F
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [(Complex.abs_re_le_norm _).trans (hC z)]
  have hG' (z) : |G z| ≤ 1 := by
    unfold G
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [(Complex.abs_im_le_norm _).trans (hC z)]
  have hF0 : ∀ z ∉ shell, F z = 0 := fun z hz => by simp [F,hf.zero _ hz]
  have hG0 : ∀ z ∉ shell, G z = 0 := fun z hz => by simp [G,hf.zero _ hz]
  have h' := hlin (fun z => (F z : ℂ)) (fun z => (G z : ℂ))
    ⟨Complex.continuous_ofReal.measurable.comp hF,⟨1,fun z => by simpa using hF' z⟩,
      fun z hz => by simp [hF0 _ hz]⟩
    ⟨Complex.continuous_ofReal.measurable.comp hG,⟨1,fun z => by simpa using hG' z⟩,
      fun z hz => by simp [hG0 _ hz]⟩
    (hreal _ hF hF' hF0) (hreal _ hG hG' hG0) (↑(C+1)) (Complex.I * ↑(C+1))
  have he : (fun z => (↑(C+1):ℂ) * (F z : ℂ) + Complex.I * ↑(C+1) * (G z : ℂ)) = f := by
    funext z
    rw [mul_assoc, ←Complex.ofReal_mul, ←Complex.ofReal_mul]
    unfold F G
    rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',mul_comm Complex.I]
    exact Complex.re_add_im (f z)
  rw [he] at h'
  exact h'

private theorem lin_left {f g h : Space → ℂ} (hf : Test f) (hg : Test g) (hh : Test h)
    (ef : Identity f h) (eg : Identity g h) (a b : ℂ) :
    Identity (fun x => a*f x + b*g x) h := by
  have hw : wave (fun x => a*f x + b*g x) h = fun t => a * wave f h t + b * wave g h t := by
    ext1 t
    unfold wave
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((amplitude hf hh t).const_mul a) ((amplitude hg hh t).const_mul b)]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have hp : (fun p : Space × Space => (a*f p.1 + b*g p.1) * h p.2) =
      (fun p => a * (f p.1 * h p.2) + b * (g p.1 * h p.2)) := by ext1 p; ring
  rw [Identity,hw,hp]
  refine ⟨(ef.1.const_mul a).add (eg.1.const_mul b),?_⟩
  rw [integral_add ((test_pair hf hh).const_mul a) ((test_pair hg hh).const_mul b),
    integral_add (ef.1.const_mul a) (eg.1.const_mul b)]
  simp only [integral_const_mul,ef.2,eg.2]

private theorem lin_right {f g h : Space → ℂ} (hf : Test f) (hg : Test g) (hh : Test h)
    (ef : Identity h f) (eg : Identity h g) (a b : ℂ) :
    Identity h (fun x => a*f x + b*g x) := by
  have hw : wave h (fun x => a*f x + b*g x) = fun t => a * wave h f t + b * wave h g t := by
    ext1 t
    unfold wave
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((amplitude hh hf t).const_mul a) ((amplitude hh hg t).const_mul b)]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have hp : (fun p : Space × Space => h p.1 * (a*f p.2 + b*g p.2)) =
      (fun p => a * (h p.1 * f p.2) + b * (h p.1 * g p.2)) := by ext1 p; ring
  rw [Identity,hw,hp]
  refine ⟨(ef.1.const_mul a).add (eg.1.const_mul b),?_⟩
  rw [integral_add ((test_pair hh hf).const_mul a) ((test_pair hh hg).const_mul b),
    integral_add (ef.1.const_mul a) (eg.1.const_mul b)]
  simp only [integral_const_mul,ef.2,eg.2]

theorem identity {f g : Space → ℂ} (hf : Test f) (hg : Test g) : Identity f g := by
  refine extend (fun F => Identity F g) ?_ (fun _ _ hf' hg' => lin_left hf' hg' hg) hf
  intro F hF hF1 hF0
  have h : Test (fun x => (F x:ℂ)) :=
    ⟨Complex.continuous_ofReal.measurable.comp hF,⟨1,fun z => by simpa using hF1 z⟩,
      fun z hz => by simp [hF0 _ hz]⟩
  refine extend (fun G => Identity (fun x => F x) G)
    (fun G hG hG1 hG0 => identity_real_unit _ _ hF hG hF1 hG1 hF0 hG0)
    (fun _ _ hf' hg' => lin_right hf' hg' h) hg

end FiniteBorsuk.Height.Incidence
