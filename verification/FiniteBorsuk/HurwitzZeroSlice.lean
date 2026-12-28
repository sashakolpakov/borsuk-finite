module

public import FiniteBorsuk.HurwitzSection

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Lattice.SectionIntegral

open FiniteBorsuk.Hurwitz.Lattice.Frame

open MeasureTheory Filter Topology Set Metric
open FiniteBorsuk.RealTransfer.System (radii radii_ae radiusMass radiusMass_pos integral_radii)
open scoped Classical Quaternion NNReal

/-!
# The zero slice of the quaternionic transform

The stabilizer of a quaternionic line acts transitively on the
orthogonal unit sphere. Consequently the group average of a point
of the sixteen-dimensional slice depends only on its radius.
-/

variable (F G : E → ℝ)

def profile (p : S × S) (r s : ℝ) := F (r • p.1.val) * G (s • p.2.val)

def average (r s : ℝ) : ℝ := ∫ p, profile F G p r s ∂orthogonalLaw

theorem profile_measurable (hF : Continuous F) (hG : Continuous G) :
    Measurable (fun z : (S × S) × ℝ × ℝ => profile F G z.1 z.2.1 z.2.2) :=
  ((hF.comp (continuous_snd.fst.smul
      (continuous_subtype_val.comp continuous_fst.fst))).mul
    (hG.comp (continuous_snd.snd.smul
      (continuous_subtype_val.comp continuous_fst.snd)))).measurable

theorem profile_bound (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) (x y : E) :
    ‖F x * G y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)

def incidenceValue :=
  ∫ p, F (polarPoint p.1) * G (polarPoint p.2) ∂Radial.incidenceLaw orthogonalLaw

theorem incidence_value (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) :
    incidenceValue F G =
      ∫ r, ∫ s, average F G r s ∂(radii 15 : Measure ℝ) ∂(radii 15 : Measure ℝ) := by
  let ρ := (radii 15 : Measure ℝ)
  let L : (S × S) × ℝ × ℝ → ℝ := fun z => profile F G z.1 z.2.1 z.2.2
  have hi : Integrable L (orthogonalLaw.prod (ρ.prod ρ)) :=
    Integrable.of_bound (profile_measurable F G hF hG).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => profile_bound _ _ hf hg _ _)
  have hm : Measurable (fun p : Polar × Polar => F (polarPoint p.1) * G (polarPoint p.2)) :=
    ((hF.comp (continuous_polarPoint.comp continuous_fst)).mul
      (hG.comp (continuous_polarPoint.comp continuous_snd))).measurable
  rw [incidenceValue,Radial.incidenceLaw,Radial.paired,
    integral_map Radial.measurable_attach.aemeasurable hm.aestronglyMeasurable]
  refine Eq.trans ?_ ((integral_prod_symm L hi).trans
    (integral_prod _ hi.integral_prod_right))
  have ha : ∀ᵐ z ∂orthogonalLaw.prod (ρ.prod ρ), z.2.1 ∈ Icc (1/2:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (radii_ae 15))
  have hb : ∀ᵐ z ∂orthogonalLaw.prod (ρ.prod ρ), z.2.2 ∈ Icc (1/2:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (radii_ae 15))
  apply integral_congr_ae
  filter_upwards [ha,hb] with z hr hs
  change F (polarPoint (z.1.1,z.2.1)) * G (polarPoint (z.1.2,z.2.2)) = _
  rw [polarPoint_eq hr,polarPoint_eq hs]
  rfl

def atZero (r : ℝ) (u : symplectic × Tail) : ℝ :=
  annulus.indicator (fun x =>
    F (rotate u.1 (r • (axis 0).val)) * G (rotate u.1 x)) (join 0 u.2)

theorem average_fiber (hF : Continuous F) (hG : Continuous G) (r : ℝ) (w : Tail) :
    (∫ g, atZero F G r (g,w) ∂Frame.law) =
      (Icc (1/2:ℝ) 1).indicator (average F G r) ‖w‖ := by
  by_cases hw : ‖w‖ ∈ Icc (1/2:ℝ) 1
  · have hmem : join 0 w ∈ annulus := by
      change ‖join 0 w‖ ∈ Icc (1/2:ℝ) 1
      rwa [join_zero_norm]
    obtain ⟨b,hb,he⟩ := join_normalize w (lt_of_lt_of_le (by norm_num) hw.1)
    rw [indicator_of_mem hw, average, orthogonalLaw,
      ← incidence_eq _ _ _ _ (axis_orthogonal (by decide : (0 : Fin 5) ≠ 1)) hb]
    have hm : Measurable (fun p : S × S => profile F G p r ‖w‖) :=
      (profile_measurable F G hF hG).comp
        (measurable_id.prodMk (measurable_const (a := (r, ‖w‖))))
    rw [incidence, integral_map ((orbit_measurable _).prodMk
      (orbit_measurable _)).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [atZero]
    rw [indicator_of_mem hmem,he,map_smul,map_smul]
    rfl
  · have hn : join 0 w ∉ annulus := by
      change ‖join 0 w‖ ∉ Icc (1/2:ℝ) 1
      rwa [join_zero_norm]
    rw [indicator_of_notMem hw]
    simp [atZero,hn]

theorem atZero_measurable (hF : Continuous F) (hG : Continuous G) :
    Measurable (Function.uncurry (atZero F G)) := by
  let Y := fun p : Params => join 0 p.2.2
  have hy : Continuous Y :=
    continuous_join.comp (continuous_const.prodMk continuous_snd.snd)
  have hf : Continuous (fun p : Params => F (rotate p.2.1 (p.1 • (axis 0).val))) :=
    hF.comp (continuous_rotate.comp (continuous_snd.fst.prodMk
      (continuous_fst.smul continuous_const)))
  have hg : Continuous (fun p : Params => G (rotate p.2.1 (Y p))) :=
    hG.comp (continuous_rotate.comp (continuous_snd.fst.prodMk hy))
  have he : Function.uncurry (atZero F G) =
      (Y ⁻¹' annulus).indicator (fun p : Params =>
        F (rotate p.2.1 (p.1 • (axis 0).val)) * G (rotate p.2.1 (Y p))) := by
    funext p
    simp only [Function.uncurry, atZero,
      Set.indicator_apply,Set.mem_preimage,Y]
  rw [he]
  exact (hf.mul hg).measurable.indicator (hy.measurable annulus_measurable)

theorem atZero_bound (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) (r : ℝ)
    (p : symplectic × Tail) : ‖atZero F G r p‖ ≤ 1 := by
  unfold atZero
  by_cases hp : join 0 p.2 ∈ annulus
  · rw [indicator_of_mem hp]
    exact profile_bound _ _ hf hg _ _
  · rw [indicator_of_notMem hp]
    simp

private theorem fixed_left {X : Type*} [MeasurableSpace X] {f : ℝ → X → ℝ}
    (hf : Measurable (Function.uncurry f)) (r : ℝ) : Measurable (f r) :=
  hf.comp ((measurable_const (a := r)).prodMk (measurable_id (α := X)))

theorem radial_value (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) (r : ℝ) :
    (∫ p, atZero F G r p ∂Frame.law.prod tailLaw) =
      tailMass * ∫ s, average F G r s ∂(radii 15 : Measure ℝ) := by
  have hm : Measurable (atZero F G r) :=
    fixed_left (atZero_measurable F G hF hG) r
  have hi : Integrable (atZero F G r) (Frame.law.prod tailLaw) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (atZero_bound _ _ hf hg r))
  rw [integral_prod_symm _ hi]
  simp_rw [average_fiber F G hF hG r]
  exact tail_integral _

def constant : ℝ := tailMass * (radiusMass 15 / radiusMass 19)

theorem constant_pos : 0 < constant :=
  mul_pos tailMass_pos (div_pos (radiusMass_pos _) (radiusMass_pos _))

theorem section_zero_real (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) :
    (∫ p, atZero F G p.1 p.2 / p.1^4 ∂law) = constant * incidenceValue F G := by
  have ha : ∀ᵐ p ∂law, p.1 ∈ Icc (1/2:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (radii_ae 19)
  have hi : Integrable (fun p : Params => atZero F G p.1 p.2 / p.1 ^ 4) law := by
    refine Integrable.of_bound
      ((atZero_measurable F G hF hG).div (measurable_fst.pow_const 4)).aestronglyMeasurable
      16 ?_
    filter_upwards [ha] with p hp
    have hb : 0 < p.1 := by linarith [hp.1]
    rw [norm_div, norm_pow, Real.norm_of_nonneg hb.le, div_le_iff₀ (by positivity)]
    apply (atZero_bound _ _ hf hg _ _).trans
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hp.1 4]
  rw [law] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_div, radial_value F G hF hG hf hg, mul_div_assoc]
  rw [integral_const_mul, Radial.radius_change,
    incidence_value F G hF hG hf hg,constant,mul_assoc]

theorem section_zero (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) :
    (∫ p, ((p.1:ℂ)^4)⁻¹ * sectionValue F G p 0 ∂law) =
      (constant:ℂ) * (incidenceValue F G:ℂ) := by
  rw [← Complex.ofReal_mul, ← section_zero_real F G hF hG hf hg, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [sectionValue, atZero]
  by_cases hp : join 0 p.2.2 ∈ annulus
  · rw [indicator_of_mem hp, indicator_of_mem hp, Complex.ofReal_div, Complex.ofReal_pow,
      div_eq_inv_mul]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    simp

end FiniteBorsuk.Hurwitz.Lattice.SectionIntegral
