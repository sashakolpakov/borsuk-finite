import FiniteBorsuk.RealSharpWave

/-! Passing from the bounded real polar-coordinate calculation to pairs of
arbitrary bounded complex functions of Euclidean shell representatives. -/

noncomputable section
open MeasureTheory Filter Set WithLp ShadowVerification ShadowVerification.Spherical
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.RealSharp.System.Shell
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

theorem moment_eq (f g : Eucl → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) (t : ℝ) :
    transform (product (fun x => f x) (fun x => g x)) t =
      moment (f ∘ radial) (g ∘ radial) t := by
  let H (p : PairSpace) := phase t p * ((f p.1 : ℂ) * g p.2)
  have hm : Measurable H :=
    (phase_measurable.comp ((measurable_const (a:=t)).prodMk measurable_id)).mul
      ((Complex.continuous_ofReal.measurable.comp (hf.comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_snd)))
  let P := Prod.map radial radial
  have hp : Measurable P := radial_continuous.measurable.prodMap radial_continuous.measurable
  have hi : Integrable (fun p => H (P p)) (angularLaw.prod angularLaw) := by
    refine Integrable.of_bound (hm.comp hp).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    simp only [H,Function.comp_apply,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (hf1 _) (abs_nonneg _) (hg1 _)
  change (∫ p, H p ∂radialLaw.prod radialLaw) = _
  rw [radialLaw,Measure.map_prod_map _ _ radial_continuous.measurable radial_continuous.measurable,
    integral_map hp.aemeasurable hm.aestronglyMeasurable,integral_prod_symm _ hi]
  unfold moment
  apply integral_congr_ae
  filter_upwards [angular_ae] with y hy
  apply integral_congr_ae
  filter_upwards [angular_ae] with x hx
  simp only [H,P,Prod.map,Function.comp_apply,phase,pointOf_eq hx,pointOf_eq hy,mul_assoc]
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem pair_eq (f g : Eucl → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    (∫ p, f p.1 * g p.2 ∂κ) = incidenceMoment (f ∘ radial) (g ∘ radial) := by
  let H (p : PairSpace) := f p.1 * g p.2
  have hm : Measurable H := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hi : Integrable (fun p => H (draw p)) law := by
    refine Integrable.of_bound (hm.comp draw_continuous.measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun p => ?_)
    simp only [H,Function.comp_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ (hf1 _) (abs_nonneg _) (hg1 _)
  change (∫ p, H p ∂κ) = _
  rw [κ,integral_map draw_continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => integral_prod_mul
    (fun x => f (x • p.1.val)) (fun y => g (y • p.2.val))

theorem identity_unit (f g : Eucl → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    Identity (product (fun x => f x) (fun x => g x)) := by
  have hF := (Complex.continuous_ofReal.measurable.comp hf)
  have hG := (Complex.continuous_ofReal.measurable.comp hg)
  have a : MemLp (fun x => (f x:ℂ)) 2 radialLaw :=
    MemLp.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun x => by simpa using hf1 x)
  have b : MemLp (fun x => (g x:ℂ)) 2 radialLaw :=
    MemLp.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall fun x => by simpa using hg1 x)
  refine ⟨integrable_product a b,incidence_integrable a b,transform_integrable a b hF hG,?_⟩
  rw [funext (moment_eq f g hf hg hf1 hg1),moment_formula _ _ (hf.comp radial_continuous.measurable)
    (hg.comp radial_continuous.measurable) (fun _ => hf1 _) (fun _ => hg1 _),
    ← pair_eq f g hf hg hf1 hg1,← integral_complex_ofReal]
  simp only [product,Complex.ofReal_mul]

def Bdd (f : Eucl → ℂ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private theorem extend (P : (Eucl → ℂ) → Prop)
    (hr : ∀ f : Eucl → ℝ, Measurable f → (∀ x, |f x| ≤ 1) → P (fun x => f x))
    (hl : ∀ f g, P f → P g → ∀ a b : ℂ, P (fun x => a * f x + b * g x))
    {f : Eucl → ℂ} (hf : Bdd f) : P f := by
  obtain ⟨C,hC⟩ := hf.2
  have hp : 0 < C+1 := by linarith [(norm_nonneg _).trans (hC 0)]
  let F (z : Eucl) := (f z).re / (C+1)
  let G (z : Eucl) := (f z).im / (C+1)
  have hF : Measurable F := (Complex.continuous_re.measurable.comp hf.1).div_const _
  have hG : Measurable G := (Complex.continuous_im.measurable.comp hf.1).div_const _
  have hF' (z) : |F z| ≤ 1 := by
    unfold F
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [(Complex.abs_re_le_norm _).trans (hC z)]
  have hG' (z) : |G z| ≤ 1 := by
    unfold G
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [(Complex.abs_im_le_norm _).trans (hC z)]
  have h := hl _ _ (hr F hF hF') (hr G hG hG') (↑(C+1)) (Complex.I * ↑(C+1))
  have he : (fun z => (↑(C+1):ℂ) * (F z : ℂ) + Complex.I * ↑(C+1) * (G z : ℂ)) = f := by
    funext z
    rw [mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul]
    unfold F G
    rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',mul_comm Complex.I]
    exact Complex.re_add_im (f z)
  rw [he] at h
  exact h

theorem identity_bdd {f g : Eucl → ℂ} (hf : Bdd f) (hg : Bdd g) :
    Identity (product f g) := by
  refine extend (fun f => Identity (product f g)) ?_ ?_ hf
  · intro u hu hb
    refine extend (fun g => Identity (product (fun x => u x) g)) (fun v hv hv1 => identity_unit u v hu hv hb hv1)
      ?_ hg
    intro f g a b c d
    have he := (a.smul c).add (b.smul d)
    convert he using 1
    funext p
    simp only [product];ring
  · intro u v a b c d
    have he := (a.smul c).add (b.smul d)
    convert he using 1
    funext p
    simp only [product];ring

end FiniteBorsuk.RealSharp.System.Shell
