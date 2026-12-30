module

public import FiniteBorsuk.HeightArcRotate

/-!
The two unnormalized weighted Fourier estimates on Height.Space.
The phase convention is exp(2πi t ⟪z,w⟫). The Jacobians are one
until the frequency change in the one-dimensional Plancherel step.
-/
@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace Classical
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {f g : Space → ℂ} {x y : Space} {s : ℝ}

/-- A single local slice in the original nine-dimensional coordinates. -/
def localIntegral (f g : Space → ℂ) (t : ℝ) :=
  ∫ p : Space × Space, osc (t*⟪p.1,p.2⟫) * f p.1 * g p.2

theorem BallWeight.integrable (hf : BallWeight x s f) : Integrable f := by
  obtain ⟨b,hb⟩ := hf.bounded
  exact (limited measurableSet_closedBall measure_closedBall_lt_top.ne
    hf.measurable.aestronglyMeasurable hb hf.zero).1

theorem BallWeight.sq (hf : BallWeight x s f) : Integrable (fun z => ‖f z‖^2) := by
  obtain ⟨b,hb⟩ := hf.bounded
  refine (limited (D:=closedBall x (radius s)) measurableSet_closedBall
    measure_closedBall_lt_top.ne (hf.measurable.norm.pow_const 2).aestronglyMeasurable
      (b:=b^2) ?_ ?_).1
  · intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _
  · intro z hz
    simp [hf.zero z hz]

theorem amplitude_integrable (hf : BallWeight x s f)
    (hg : BallWeight y s g) (t : ℝ) :
    Integrable (fun p : Space × Space => osc (t*⟪p.1,p.2⟫)*f p.1*g p.2) := by
  apply (hf.integrable.norm.mul_prod hg.integrable.norm).mono'
  · refine (Measurable.mul (Measurable.mul ?_ (hf.measurable.comp measurable_fst))
      (hg.measurable.comp measurable_snd)).aestronglyMeasurable
    unfold osc
    fun_prop
  · exact Eventually.of_forall fun p => by simp only [norm_mul,osc_unit,one_mul,le_refl]

theorem local_integral_eq (hf : BallWeight x s f) (hg : BallWeight y s g) (t : ℝ) :
    localIntegral f g t =
      ∫ z : Space, ∫ w : Space, osc (t*⟪z,w⟫)*f z*g w :=
  integral_prod _ (amplitude_integrable hf hg t)

theorem pull_zero (hf : BallWeight x s f) {P : Space ≃ᵐ Block}
    (hp : P x = (‖x‖,0,0)) (hd : ∀ z, dist z x^2 = metricSq (P z) (P x))
    {a : ℝ} (ha : a ∉ interval s ‖x‖) (z : E) (u : ℝ) :
    pull P f a z u = 0 :=
  hf.zero _ (fun e => ha (components (z:=(a,z,u)) hp hd e).1)

theorem cost_eq (hf : BallWeight x s f) {P : Space ≃ᵐ Block}
    (hp : P x = (‖x‖,0,0)) (hd : ∀ z, dist z x^2 = metricSq (P z) (P x))
    (hv : MeasurePreserving P) :
    cost s ‖x‖ (pull P f) = lpNorm f 2 volume := by
  let G := fun p : Block => ‖f (P.symm p)‖^2
  have h : Integrable G := (hv.symm P).integrable_comp_of_integrable hf.sq
  have eq : (∫ a, mass (pull P f a)) = ∫ z, ‖f z‖^2 := by
    rw [← (hv.symm P).integral_comp' (fun z => ‖f z‖^2)]
    change _ = ∫ p, G p
    refine Eq.trans ?_ (integral_prod _ h).symm
    refine integral_congr_ae ?_
    filter_upwards [h.prod_right_ae] with a ha
    exact (integral_prod _ ha).symm
  rw [cost,strip,setIntegral_eq_integral_of_forall_compl_eq_zero,eq,
    ← norm_sq hf.measurable.aestronglyMeasurable,Real.sqrt_sq lpNorm_nonneg]
  intro a ha
  simp only [mass,pull_zero hf hp hd ha,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]

private theorem rearrange {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)] :
    MeasurePreserving (fun p : (X × X) × Y × Y => ((p.1.1,p.2.1),(p.1.2,p.2.2))) := by
  let μ := (volume : Measure X)
  let ν := (volume : Measure Y)
  have partialRepack : MeasurePreserving (fun p : (X × X) × Y => ((p.1.1,p.2),p.1.2)) :=
    ((measurePreserving_prodAssoc μ ν μ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ μ ν))
  exact (measurePreserving_prodAssoc (μ.prod ν) μ ν).comp
    ((partialRepack.prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc (μ.prod μ) ν ν).symm MeasurableEquiv.prodAssoc))

abbrev Grouped := (ℝ × ℝ) × (E × E) × ℝ × ℝ

private def reorder (U : Rotation) (p : Grouped) :=
  ((leftMap U).symm (p.1.1,p.2.1.2,p.2.2.1),
   (rightMap U).symm (p.1.2,p.2.1.1,p.2.2.2))

private theorem reorder_volume (U : Rotation) : MeasurePreserving (reorder U) := by
  have hE := (rearrange (X:=E) (Y:=ℝ)).comp
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id (volume : Measure (ℝ × ℝ))))
  exact (((left_volume U).symm (leftMap U)).prod
    ((right_volume U).symm (rightMap U))).comp
    ((rearrange (X:=ℝ) (Y:=E × ℝ)).comp
      ((MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod hE))

private theorem expand_four {H : (E × E) × ℝ × ℝ → ℂ} (h : Integrable H) :
    (∫ p, H p) = ∫ w, ∫ z, ∫ u, ∫ v, H ((w,z),u,v) := by
  refine (integral_prod _ h).trans ((integral_prod _ h.integral_prod_left).trans ?_)
  have he : ∀ᵐ w : E, ∀ᵐ z : E, Integrable (fun uv => H ((w,z),uv)) :=
    Measure.ae_ae_of_ae_prod h.prod_right_ae
  refine integral_congr_ae (he.mono fun w hw => ?_)
  exact integral_congr_ae (hw.mono fun z hz => integral_prod _ hz)

theorem local_as_both (hf : BallWeight x s f) (hg : BallWeight y s g)
    {U : Rotation} (hx : U x = spine 0 ‖x‖) (hy : U y = spine 1 ‖y‖) (t : ℝ) :
    localIntegral f g t =
      both s ‖x‖ ‖y‖ (pull (leftMap U) f) (pull (rightMap U) g) t := by
  let H := fun p : Space × Space => osc (t*⟪p.1,p.2⟫) * f p.1 * g p.2
  let J := H ∘ reorder U
  have h : Integrable H := amplitude_integrable hf hg t
  have r := reorder_volume U
  have hi : Integrable J := r.integrable_comp_of_integrable h
  have e : localIntegral f g t = ∫ p, J p := by
    calc
      localIntegral f g t = ∫ p, H p ∂volume.map (reorder U) := by rw [r.map_eq]; rfl
      _ = _ := integral_map (f:=H) r.measurable.aemeasurable
          (by rw [r.map_eq]; exact h.aestronglyMeasurable)
  rw [e]
  refine (integral_prod _ hi).trans ?_
  rw [both,pairLaw,strip,strip,Measure.prod_restrict]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae ?_
    filter_upwards [hi.prod_right_ae] with p h'
    rw [expand_four h',fixed_expand]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [J,H,Function.comp_apply,reorder,pull]
    rw [cross U,(leftMap U).apply_symm_apply,(rightMap U).apply_symm_apply]
  · intro p hp
    rcases not_and_or.mp hp with ha | hc
    · have hz := pull_zero hf (left_axis U hx) (fun z => left_metric U z x) ha
      simp only [fixed_expand,hz,mul_zero,zero_mul,integral_zero]
    · have hz := pull_zero hg (right_axis U hy) (fun z => right_metric U z y) hc
      simp only [fixed_expand,hz,mul_zero,integral_zero]

theorem local_weighted (hf : BallWeight x s f) (hg : BallWeight y s g)
    (hs : 0 < s) (hx : 1/3 ≤ ‖x‖ - radius s) (hy : 1/3 ≤ ‖y‖ - radius s)
    (hp : ⟪x,y⟫ = 0) {w : ℝ → ℝ} {C : ℝ} (hm : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (hc : 0 ≤ C) (hw : Accept (radius s) w C) :
    Integrable (fun t => w t * ‖localIntegral f g t‖) ∧
      (∫ t, w t * ‖localIntegral f g t‖) ≤
        3*C*(2*radius s)*lpNorm f 2 volume*lpNorm g 2 volume := by
  obtain ⟨U,l,r⟩ := align hp
  have h := both_weighted (hf.sheet (left_axis U l) (fun z => left_metric U z x))
    (hg.sheet (right_axis U r) (fun z => right_metric U z y)) hs hx hy hm hn hc hw
  rw [cost_eq hf (left_axis U l) (fun z => left_metric U z x) (left_volume U),
    cost_eq hg (right_axis U r) (fun z => right_metric U z y) (right_volume U)] at h
  simp_rw [local_as_both hf hg l r]
  exact h

theorem local_tail (hf : BallWeight x s f) (hg : BallWeight y s g)
    (hs : 0 < s) (hx : 1/3 ≤ ‖x‖ - radius s) (hy : 1/3 ≤ ‖y‖ - radius s)
    (hp : ⟪x,y⟫ = 0) {W : ℝ} (hW : 0 < W) :
    IntegrableOn (fun t => ‖localIntegral f g t‖) {t : ℝ | W < |t|} ∧
      (∫ t in {t : ℝ | W < |t|}, ‖localIntegral f g t‖) ≤
        10*s*W^((-7:ℝ)/2)*lpNorm f 2 volume*lpNorm g 2 volume := by
  obtain ⟨U,l,r⟩ := align hp
  have h := both_tail (hf.sheet (left_axis U l) (fun z => left_metric U z x))
    (hg.sheet (right_axis U r) (fun z => right_metric U z y)) hs hx hy hW
  rw [cost_eq hf (left_axis U l) (fun z => left_metric U z x) (left_volume U),
    cost_eq hg (right_axis U r) (fun z => right_metric U z y) (right_volume U)] at h
  simp_rw [local_as_both hf hg l r]
  exact h

theorem local_moment (hf : BallWeight x s f) (hg : BallWeight y s g)
    (hs : 0 < s) (hx : 1/3 ≤ ‖x‖ - radius s) (hy : 1/3 ≤ ‖y‖ - radius s)
    (hp : ⟪x,y⟫ = 0) :
    Integrable (fun t => |t| * ‖localIntegral f g t‖) ∧
      (∫ t, |t| * ‖localIntegral f g t‖) ≤
        50*s^6*lpNorm f 2 volume*lpNorm g 2 volume := by
  obtain ⟨U,l,r⟩ := align hp
  have h := both_moment (hf.sheet (left_axis U l) (fun z => left_metric U z x))
    (hg.sheet (right_axis U r) (fun z => right_metric U z y)) hs hx hy
  rw [cost_eq hf (left_axis U l) (fun z => left_metric U z x) (left_volume U),
    cost_eq hg (right_axis U r) (fun z => right_metric U z y) (right_volume U)] at h
  simp_rw [local_as_both hf hg l r]
  exact h

end FiniteBorsuk.HeightArc.Smooth
