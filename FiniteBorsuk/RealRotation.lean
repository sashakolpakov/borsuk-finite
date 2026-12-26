import FiniteBorsuk.RealNine

/-!
# Angular disintegration by simultaneous Haar rotation

A pair of unit vectors is classified up to rotations and reflections by
its inner product. Haar averaging over that orbit gives a continuous
function of the inner product even for bounded measurable marks. We
prove continuity by translation in L² on the rotation group and descent
through the continuous orbit map to the sphere.
-/

noncomputable section
namespace FiniteBorsuk.RealTransfer.System

open MeasureTheory Filter Topology ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.RealCap ShadowVerification.OrthogonalHaar
open scoped Classical

private def clipLatitude (a : ℝ) := (Set.projIcc (-1 : ℝ) 1 (by norm_num) a).val

private lemma clip_of_abs {a : ℝ} (ha : |a| ≤ 1) : clipLatitude a = a := by
  unfold clipLatitude
  rw [Set.projIcc_of_mem _ (show a ∈ Set.Icc (-1 : ℝ) 1 from abs_le.mp ha)]

private lemma norm_sphere (x : S) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

/-- Representative on the signed latitude, extended constantly past
both poles. -/
def latitudePoint (a : ℝ) : S :=
  ⟨clipLatitude a • (axis 0 : E) + Real.sqrt (1 - clipLatitude a ^ 2) • (axis 1 : E), by
    have ha : clipLatitude a ∈ Set.Icc (-1 : ℝ) 1 :=
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) a).property
    have h : 0 ≤ 1 - clipLatitude a ^ 2 := by nlinarith [ha.1, ha.2]
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, axes_orthogonal,
      norm_smul, norm_smul, norm_sphere, norm_sphere, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt h]
    ring⟩

theorem continuous_latitudePoint : Continuous latitudePoint := by
  have hc : Continuous clipLatitude := continuous_subtype_val.comp continuous_projIcc
  apply Continuous.subtype_mk
  exact (hc.smul continuous_const).add
    ((continuous_const.sub (hc.pow 2)).sqrt.smul continuous_const)

theorem latitudePoint_zero : latitudePoint 0 = axis 1 := by
  apply Subtype.ext
  simp [latitudePoint, clip_of_abs (show |(0:ℝ)| ≤ 1 by simp)]

theorem latitudePoint_inner {a : ℝ} (ha : |a| ≤ 1) :
    inner ℝ (axis 0 : E) (latitudePoint a : E) = a := by
  simp only [latitudePoint, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sphere, axes_orthogonal, clip_of_abs ha, one_pow, mul_one, mul_zero, add_zero]

def angularAverage (f g : S → ℝ) (a : ℝ) : ℝ :=
  ∫ R, f (rotate R (axis 0)) * g (rotate R (latitudePoint a)) ∂haar E

private abbrev Rot := OrthogonalHaar.Group E

private theorem continuous_orbit (x : S) : Continuous (fun R : Rot => rotate R x) :=
  rotate_continuous.comp (continuous_id.prodMk continuous_const)

private theorem on_orbits (f g : S → ℝ) (x y : S) :
    (∫ R, f (rotate R x) * g (rotate R y) ∂haar E) =
      angularAverage f g (inner ℝ (x : E) (y : E)) := by
  have h : |inner ℝ (x : E) (y : E)| ≤ 1 := by
    simpa only [norm_sphere, mul_one] using abs_real_inner_le_norm (x : E) (y : E)
  obtain ⟨T, hx, hy⟩ := OrthogonalFrame.exists_pair_of_inner_eq
    (axis 0) (latitudePoint (inner ℝ (x : E) (y : E))) x y (latitudePoint_inner h)
  have he := integral_mul_right_eq_self (μ := haar E)
    (fun R => f (rotate R (axis 0)) *
      g (rotate R (latitudePoint (inner ℝ (x : E) (y : E))))) T
  simpa only [rotate_mul, hx, hy, angularAverage] using he

theorem angularAverage_measurable {f g : S × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ × ℝ =>
      angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2) := by
  let F (z : ℝ × ℝ × ℝ) (R : Rot) :=
    f (rotate R (axis 0), z.1) * g (rotate R (latitudePoint z.2.2), z.2.1)
  have hm : Measurable (Function.uncurry F) :=
    (hf.comp (((continuous_orbit _).comp continuous_snd).prodMk continuous_fst.fst).measurable).mul
      (hg.comp ((rotate_continuous.comp (continuous_snd.prodMk
        (continuous_latitudePoint.comp continuous_fst.snd.snd))).prodMk
        continuous_fst.snd.fst).measurable)
  exact (hm.stronglyMeasurable.integral_prod_right (f := F) (ν := haar E)).measurable

private theorem translate_continuous (F G : Rot → ℝ) (hF : MemLp F 2 (haar E))
    (hG : MemLp G 2 (haar E)) :
    Continuous (fun T : Rot => ∫ R, F R * G (R*T) ∂haar E) := by
  let τ (T : Rot) : C(Rot, Rot) := ⟨(· * T), continuous_mul_const T⟩
  have hτ : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.mul continuous_fst
  have hmp (T : Rot) : MeasurePreserving (τ T) (haar E) (haar E) :=
    measurePreserving_mul_right (haar E) T
  let u := hF.toLp F
  let v := hG.toLp G
  have hc : Continuous (fun T => Lp.compMeasurePreserving (τ T) (hmp T) v) :=
    continuous_const.compMeasurePreservingLp hτ hmp (by norm_num)
  have hi : Continuous (fun T => inner ℝ u (Lp.compMeasurePreserving (τ T) (hmp T) v)) :=
    continuous_const.inner hc
  refine hi.congr fun T => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  have he := (Lp.coeFn_compMeasurePreserving v (hmp T)).trans
    ((hmp T).quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp)
  filter_upwards [hF.coeFn_toLp, he] with R hr hr'
  rw [Real.inner_apply, hr']
  exact congrArg (fun t => t * G (R*T)) hr

variable {f g : S → ℝ} (hf : Measurable f) (hg : Measurable g)
  (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1)

include hf hg hf1 hg1 in
theorem angularAverage_continuous : Continuous (angularAverage f g) := by
  let orbit (R : Rot) := rotate R (axis 0)
  have ho : Continuous orbit := continuous_orbit _
  have hsur : Function.Surjective orbit := fun x =>
    (exists_exchange (axis 0) x).imp fun _ h => h.1
  let H := fun y : S => ∫ R, f (orbit R) * g (rotate R y) ∂haar E
  have hH : Continuous H := by
    apply (ho.isClosedMap.isQuotientMap ho hsur).continuous_iff.mpr
    refine translate_continuous (f ∘ orbit) (g ∘ orbit) ?_ ?_
    · exact MemLp.of_bound (hf.comp ho.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun R => (Real.norm_eq_abs _).trans_le (hf1 _))
    · exact MemLp.of_bound (hg.comp ho.measurable).aestronglyMeasurable 1
        (Eventually.of_forall fun R => (Real.norm_eq_abs _).trans_le (hg1 _))
  exact hH.comp continuous_latitudePoint

theorem angularAverage_bound (_hf : Measurable f) (_hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) (a : ℝ) : |angularAverage f g a| ≤ 1 := by
  have h (R : Rot) : ‖f (rotate R (axis 0)) * g (rotate R (latitudePoint a))‖ ≤ 1 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _)).trans (hg1 _)
  simpa only [angularAverage, Real.norm_eq_abs, probReal_univ, one_mul, mul_one] using
    norm_integral_le_of_norm_le_const (μ := haar E) (Eventually.of_forall h)

include hf hg in
theorem angularAverage_zero (_hf1 : ∀ x, |f x| ≤ 1) (_hg1 : ∀ x, |g x| ≤ 1) :
    angularAverage f g 0 =
      ∫ p, f p.1 * g p.2 ∂OrthogonalIncidence.measure (axis 0) (axis 1) := by
  have hm : Measurable (fun p : S × S => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  unfold angularAverage OrthogonalIncidence.measure
  rw [latitudePoint_zero, integral_map
    (OrthogonalIncidence.frame_continuous _ _).measurable.aemeasurable hm.aestronglyMeasurable]
  rfl


private abbrev sphereProb := probability (volume : Measure E)
private abbrev pairProb := sphereProb.prod sphereProb

private def actPair (R : Rot) (p : S × S) := (rotate R p.1, rotate R p.2)

private theorem average_rotation (H : S × S → ℂ) (hH : Measurable H)
    {C : ℝ} (hb : ∀ p, ‖H p‖ ≤ C) :
    (∫ p, H p ∂pairProb) = ∫ p, ∫ R, H (actPair R p) ∂haar E ∂pairProb := by
  have hm (R : Rot) : MeasurePreserving (actPair R) pairProb pairProb :=
    (SphericalRotation.measurePreserving_rotate volume R).prod
      (SphericalRotation.measurePreserving_rotate volume R)
  have he (R : Rot) : (∫ p, H (actPair R p) ∂pairProb) = ∫ p, H p ∂pairProb := by
    have h := integral_map (μ := pairProb) (hm R).measurable.aemeasurable
      hH.aestronglyMeasurable
    rw [(hm R).map_eq] at h
    exact h.symm
  have ha : Continuous (Function.uncurry actPair) :=
    (rotate_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (rotate_continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  have hi : Integrable (Function.uncurry (fun R p => H (actPair R p)))
      ((haar E).prod pairProb) :=
    Integrable.of_bound (hH.comp ha.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
  rw [← integral_integral_swap hi]
  simp_rw [he]
  simp

include hf hg hf1 hg1 in
/-- Simultaneous rotation retains every test of the inner product.
The remaining angular factor is the continuous orbit average. -/
theorem angularAverage_integral (k : ℝ → ℂ) (hk : Continuous k) :
    (∫ p : S × S, k (inner ℝ p.1.val p.2.val) * (f p.1 : ℂ) * (g p.2 : ℂ)
      ∂(probability (volume : Measure E)).prod (probability (volume : Measure E))) =
    ∫ p : S × S, k (inner ℝ p.1.val p.2.val) * angularAverage f g (inner ℝ p.1.val p.2.val)
      ∂(probability (volume : Measure E)).prod (probability (volume : Measure E)) := by
  let K := fun p : S × S => k (inner ℝ p.1.val p.2.val)
  let H := fun p : S × S => K p * (f p.1 : ℂ) * (g p.2 : ℂ)
  have hK : Continuous K :=
    hk.comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))
  have hH : Measurable H :=
    (hK.measurable.mul (Complex.measurable_ofReal.comp (hf.comp measurable_fst))).mul
      (Complex.measurable_ofReal.comp (hg.comp measurable_snd))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hb (p : S × S) : ‖H p‖ ≤ C := by
    unfold H
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (hg1 _)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hf1 _)).trans (hC p (Set.mem_univ _)))
  refine (average_rotation H hH hb).trans ?_
  apply integral_congr_ae
  filter_upwards with p
  rw [← on_orbits, ← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with R
  simp only [H, K, actPair, rotate_inner, Complex.ofReal_mul, mul_assoc]

end FiniteBorsuk.RealTransfer.System
