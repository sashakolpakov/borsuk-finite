module

public import FiniteBorsuk.RealSlices

/-!
# Averaging bounded measurable marks over a radial law

The original and incidence measures use different radius distributions.
Absolute continuity in one direction suffices to compare the zero sets.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace FiniteBorsuk.RealTransfer.System.Mark

variable {n : ℕ} {A : System n} [MeasurableSpace A.Params]
    {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]

def left (f : Mark A Ω) : Mark A (Ω × Ω) :=
  ⟨fun p => f.eval (p.1, p.2.1),
    f.measurable.comp (measurable_fst.prodMk measurable_snd.fst), fun _ => f.bounds _⟩

def right (f : Mark A Ω) : Mark A (Ω × Ω) :=
  ⟨fun p => f.eval (p.1, p.2.2),
    f.measurable.comp (measurable_fst.prodMk measurable_snd.snd), fun _ => f.bounds _⟩

theorem integrable_bounded {W : Type*} [MeasurableSpace W] {m : Measure W}
    [IsFiniteMeasure m] {h : W → ℝ} (hm : Measurable h)
    (hb : ∀ z, h z ∈ Set.Icc 0 1) : Integrable h m := by
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
    exact (hb z).2

theorem section_int (f : Mark A Ω) (μ : Measure Ω) [IsFiniteMeasure μ] (b : A.Params) :
    Integrable (fun w => f.eval (b,w)) μ :=
  integrable_bounded (f.measurable.comp (measurable_const.prodMk measurable_id))
    (fun _ => f.bounds _)

theorem product_int (f g : Mark A Ω) (μ : Measure Ω) [IsFiniteMeasure μ] (b : A.Params) :
    Integrable (fun w => f.eval (b,w) * g.eval (b,w)) μ := by
  refine integrable_bounded (Measurable.mul
    (f.measurable.comp (measurable_const.prodMk measurable_id))
    (g.measurable.comp (measurable_const.prodMk measurable_id))) ?_
  exact fun w => ⟨mul_nonneg (f.bounds _).1 (g.bounds _).1,
    ((mul_le_of_le_one_left (g.bounds _).1 (f.bounds _).2).trans (g.bounds _).2)⟩

def average (f : Mark A Ω) (μ : Measure Ω) (b : A.Params) := ∫ w, f.eval (b,w) ∂μ

theorem average_bounds (f : Mark A Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (b : A.Params) :
    f.average μ b ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg fun w => (f.bounds (b,w)).1, ?_⟩
  simpa [average] using integral_mono (f.section_int μ b) (integrable_const (1 : ℝ))
    (fun w => (f.bounds (b,w)).2)

theorem average_int [BorelSpace A.Params] (f : Mark A Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Integrable (f.average μ) A.law :=
  integrable_bounded (f.measurable.stronglyMeasurable.integral_prod_right
    (f := fun b w => f.eval (b,w)) (ν := μ)).measurable (f.average_bounds μ)

variable (f : Mark A (Ω × R)) (ν : Measure R) [IsProbabilityMeasure ν]

def fiber : Mark A Ω where
  eval p := ∫ r, f.eval (p.1,p.2,r) ∂ν
  measurable := by
    have hm : Measurable (fun z : (A.Params × Ω) × R => f.eval (z.1.1,z.1.2,z.2)) :=
      f.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right
      (f := fun (p : A.Params × Ω) r => f.eval (p.1,p.2,r)) (ν := ν)).measurable
  bounds p := by
    have hi : Integrable (fun r => f.eval (p.1,p.2,r)) ν :=
      integrable_bounded (f.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))) (fun _ => f.bounds _)
    refine ⟨integral_nonneg fun r => (f.bounds (p.1,p.2,r)).1, ?_⟩
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun r => (f.bounds (p.1,p.2,r)).2)

theorem fiber_zero (μ : Measure R) [IsProbabilityMeasure μ] (hμ : μ ≪ ν)
    (p : A.Params × Ω) (hz : (f.fiber ν).eval p = 0) : (f.fiber μ).eval p = 0 := by
  have hi : Integrable (fun r => f.eval (p.1,p.2,r)) ν :=
    integrable_bounded (f.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) (fun _ => f.bounds _)
  have hz' := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun r => (f.bounds (p.1,p.2,r)).1) hi).mp hz
  exact integral_eq_zero_of_ae (hμ.ae_le hz')

end FiniteBorsuk.RealTransfer.System.Mark
