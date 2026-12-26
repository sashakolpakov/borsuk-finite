module

public import FiniteBorsuk.HurwitzPolarDecay
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Extension of real inversion to measurable marks

Bounded continuous tests on the Euclidean annulus approximate arbitrary
bounded measurable marks in polar coordinates. Both incidence marginals
are absolutely continuous with respect to the volume law. On the Fourier
side the integrable majorant is independent of the approximating tests.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer.System (radii radii_ac)
open scoped ENNReal NNReal

namespace FiniteBorsuk.Hurwitz.Lattice

/-- Real inversion for continuous Euclidean tests bounded by one. -/
def TestFormula (c : ℝ≥0) : Prop :=
  ∀ (F G : E → ℝ), Continuous F → Continuous G →
    (∀ x, |F x| ≤ 1) → (∀ x, |G x| ≤ 1) →
    (∫ t, polarMoment (F ∘ polarPoint) (G ∘ polarPoint) t) =
      (c : ℂ) * (↑(∫ p, F (polarPoint p.1) * G (polarPoint p.2)
        ∂Radial.incidenceLaw Frame.orthogonalLaw) : ℂ)

/-- The only Fourier identity needed is on the real shell. -/
def RealFormula (c : ℝ≥0) : Prop :=
  ∀ (f g : Polar → ℝ), Measurable f → Measurable g →
    (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    (∫ t, polarMoment f g t) =
      (c : ℂ) * (↑(∫ p, f p.1 * g p.2 ∂Radial.incidenceLaw Frame.orthogonalLaw) : ℂ)

private abbrev volumePolar : Measure Polar := polarLaw
private abbrev incidencePolar := Radial.incidenceLaw Frame.orthogonalLaw
private abbrev incidenceRadii : Measure ℝ := radii 15

/-- The endpoint laws have radial exponent 15 instead of 19. -/
theorem incidence_first :
    QuasiMeasurePreserving Prod.fst (Radial.incidenceLaw Frame.orthogonalLaw)
      (polarLaw : Measure Polar) := by
  refine ⟨measurable_fst,?_⟩
  rw [Radial.incidenceLaw,Radial.paired,
    Measure.map_map measurable_fst Radial.measurable_attach]
  have hp := (Frame.first (Frame.axis 0) (Frame.axis 1)).prod
    (measurePreserving_fst (μ := incidenceRadii) (ν := incidenceRadii))
  exact hp.map_eq.symm ▸ (Measure.AbsolutelyContinuous.rfl (μ := angular)).prod
    (radii_ac 15 19)

theorem incidence_second :
    QuasiMeasurePreserving Prod.snd (Radial.incidenceLaw Frame.orthogonalLaw)
      (polarLaw : Measure Polar) := by
  refine ⟨measurable_snd,?_⟩
  rw [Radial.incidenceLaw,Radial.paired,
    Measure.map_map measurable_snd Radial.measurable_attach]
  have hp := (Frame.second (Frame.axis 0) (Frame.axis 1)).prod
    (measurePreserving_snd (μ := incidenceRadii) (ν := incidenceRadii))
  exact hp.map_eq.symm ▸ (Measure.AbsolutelyContinuous.rfl (μ := angular)).prod
    (radii_ac 15 19)

private theorem continuous_approx {f : E → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ F : ℕ → E → ℝ, (∀ n, Continuous (F n)) ∧ (∀ n x, |F n x| ≤ 1) ∧
      ∀ᵐ x ∂annulusLaw, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  have hf : MemLp f 1 annulusLaw :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hb x)
  choose G hG _ using fun n : ℕ =>
    hf.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (pow_ne_zero n (by norm_num : (1/2 : ℝ≥0∞) ≠ 0))
  have hl : Tendsto (fun n => eLpNorm ((G n : E → ℝ) - f) 1 annulusLaw) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0∞) < 1))
      (fun _ => bot_le) ?_
    intro n
    exact (eLpNorm_sub_comm _ _ _ _).trans_le (hG n)
  have ht : TendstoInMeasure annulusLaw (fun n => (G n : E → ℝ)) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl
  obtain ⟨m,_,h⟩ := ht.exists_seq_tendsto_ae
  let clip (y : ℝ) := (Set.projIcc (-1) 1 (by norm_num) y).val
  have hc : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  refine ⟨fun n x => clip (G (m n) x),fun n => hc.comp (G (m n)).continuous,
    fun _ _ => abs_le.mpr (Set.projIcc _ _ _ _).property,?_⟩
  filter_upwards [h] with x hx
  have he : clip (f x) = f x :=
    congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) (abs_le.mp (hb x)))
  have hp := (hc.tendsto _).comp hx
  rw [he] at hp
  exact hp

/-- The same approximants converge for the volume law and at both
endpoints of almost every incident pair. -/
theorem polar_approx {f : Polar → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ∃ F : ℕ → E → ℝ, (∀ n, Continuous (F n)) ∧ (∀ n x, |F n x| ≤ 1) ∧
      ∀ᵐ x ∂(polarLaw : Measure Polar), Tendsto (fun n => F n (polarPoint x)) atTop (𝓝 (f x)) := by
  obtain ⟨p,hp,hi⟩ := polarPoint_inverse
  obtain ⟨F,hF,hb',ht⟩ := continuous_approx (hm.comp hp) (fun x => hb (p x))
  refine ⟨F,hF,hb',?_⟩
  filter_upwards [polarPoint_preserving.quasiMeasurePreserving.ae ht,hi] with x hx he
  simpa only [Function.comp_apply,he] using hx

private def marked (f g : Polar → ℝ) (t : Arch) (z : Polar × Polar) : ℂ :=
  polarWave t z.1 z.2 * (f z.1 : ℂ) * (g z.2 : ℂ)

private theorem measurable_marked {f g : Polar → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (Function.uncurry (marked f g)) :=
  (polarWave_continuous.measurable.mul
    (Complex.continuous_ofReal.measurable.comp (hf.comp measurable_snd.fst))).mul
      (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_snd.snd))

theorem measurable_moment {f g : Polar → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (polarMoment f g) :=
  ((measurable_marked hf hg).stronglyMeasurable.integral_prod_right
    (f := marked f g) (ν := volumePolar.prod volumePolar)).measurable

private theorem product_limit {μ : Measure (Polar × Polar)}
    (h₁ : QuasiMeasurePreserving Prod.fst μ volumePolar)
    (h₂ : QuasiMeasurePreserving Prod.snd μ volumePolar)
    {F G : ℕ → Polar → ℝ} {f g : Polar → ℝ}
    (he : ∀ᵐ x ∂volumePolar, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hk : ∀ᵐ x ∂volumePolar, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => F n z.1) atTop (𝓝 (f z.1)) ∧
      Tendsto (fun n => G n z.2) atTop (𝓝 (g z.2)) := by
  let P (x : Polar) := Tendsto (fun n => F n x) atTop (𝓝 (f x))
  let Q (x : Polar) := Tendsto (fun n => G n x) atTop (𝓝 (g x))
  exact (h₁.ae (p := P) he).and (h₂.ae (p := Q) hk)

private theorem moment_limit
    {F G : ℕ → Polar → ℝ} {f g : Polar → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hb : ∀ n x, |F n x| ≤ 1) (hd : ∀ n x, |G n x| ≤ 1)
    (he : ∀ᵐ x ∂volumePolar, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hk : ∀ᵐ x ∂volumePolar, Tendsto (fun n => G n x) atTop (𝓝 (g x))) (t : Arch) :
    Tendsto (fun n => polarMoment (F n) (G n) t) atTop (𝓝 (polarMoment f g t)) := by
  unfold polarMoment
  refine tendsto_integral_of_dominated_convergence
    (μ := volumePolar.prod volumePolar) (F := fun n => marked (F n) (G n) t)
    (f := marked f g t) (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
  · intro n
    exact ((measurable_marked (hF n) (hG n)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun z => ?_
    simp only [marked,norm_mul,norm_polarWave,Complex.norm_real,Real.norm_eq_abs,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd n _)).trans (hb n _)
  · have hz : ∀ᵐ z ∂volumePolar.prod volumePolar,
        Tendsto (fun n => F n z.1) atTop (𝓝 (f z.1)) ∧
        Tendsto (fun n => G n z.2) atTop (𝓝 (g z.2)) :=
      product_limit (F := F) (G := G) (f := f) (g := g)
        Measure.quasiMeasurePreserving_fst Measure.quasiMeasurePreserving_snd he hk
    filter_upwards [hz] with z h
    have hq : Tendsto (fun _ : ℕ => polarWave t z.1 z.2) atTop (𝓝 (polarWave t z.1 z.2)) :=
      tendsto_const_nhds
    have hx : Tendsto (fun n => (F n z.1 : ℂ)) atTop (𝓝 (f z.1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp h.1
    have hy : Tendsto (fun n => (G n z.2 : ℂ)) atTop (𝓝 (g z.2 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp h.2
    exact (hq.mul hx).mul hy

private theorem fourier_limit
    {F G : ℕ → Polar → ℝ} {f g : Polar → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hb : ∀ n x, |F n x| ≤ 1) (hd : ∀ n x, |G n x| ≤ 1)
    (he : ∀ᵐ x ∂volumePolar, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hk : ∀ᵐ x ∂volumePolar, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ t, polarMoment (F n) (G n) t) atTop (𝓝 (∫ t, polarMoment f g t)) := by
  obtain ⟨M,hM,hm⟩ := polar_bound
  exact tendsto_integral_of_dominated_convergence (F := fun n => polarMoment (F n) (G n))
    (f := polarMoment f g) M
    (fun n => (measurable_moment (hF n) (hG n)).aestronglyMeasurable)
    hM (fun n => Eventually.of_forall (hm _ _ (hF n) (hG n) (hb n) (hd n)))
    (Eventually.of_forall (moment_limit hF hG hb hd he hk))

private theorem incidence_limit
    {F G : ℕ → Polar → ℝ} {f g : Polar → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hb : ∀ n x, |F n x| ≤ 1) (hd : ∀ n x, |G n x| ≤ 1)
    (he : ∀ᵐ x ∂volumePolar, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hk : ∀ᵐ x ∂volumePolar, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ z, F n z.1 * G n z.2 ∂incidencePolar) atTop
      (𝓝 (∫ z, f z.1 * g z.2 ∂incidencePolar)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const 1) ?_ ?_
  · intro n
    exact (((hF n).comp measurable_fst).mul ((hG n).comp measurable_snd)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd n _)).trans (hb n _)
  · filter_upwards [product_limit (F := F) (G := G) (f := f) (g := g)
      incidence_first incidence_second he hk] with z h
    exact h.1.mul h.2

/-- Bounded-measurable real inversion follows from continuous inversion
with the very same constant. -/
theorem real_of_test {c : ℝ≥0} (h : TestFormula c) : RealFormula c := by
  intro f g hf hg hb hd
  obtain ⟨F,hF,hfb,he⟩ := polar_approx hf hb
  obtain ⟨G,hG,hgb,hk⟩ := polar_approx hg hd
  let u (n : ℕ) := F n ∘ polarPoint
  let v (n : ℕ) := G n ∘ polarPoint
  have hu (n : ℕ) : Measurable (u n) := (hF n).measurable.comp continuous_polarPoint.measurable
  have hv (n : ℕ) : Measurable (v n) := (hG n).measurable.comp continuous_polarPoint.measurable
  have hub (n : ℕ) (x : Polar) : |u n x| ≤ 1 := hfb n _
  have hvb (n : ℕ) (x : Polar) : |v n x| ≤ 1 := hgb n _
  have hl := fourier_limit hu hv hub hvb he hk
  have hr := (Complex.continuous_ofReal.tendsto _).comp (incidence_limit hu hv hub hvb he hk)
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall fun n =>
    h (F n) (G n) (hF n) (hG n) (hfb n) (hgb n))) (tendsto_const_nhds.mul hr)

end FiniteBorsuk.Hurwitz.Lattice
