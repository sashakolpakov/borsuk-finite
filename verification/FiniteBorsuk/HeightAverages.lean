import FiniteBorsuk.HeightMeasure
import PointCount.Cells
import LeanShadow.SphericalProjective

/-!
One cell of the sixteen truncations in Section 7.1. The noise variable
can carry both the ball displacement and the next arithmetic digit.
Its probability law need not have atoms. The displacement may depend
on the digit, but cannot depend on the center within the cell.
-/

noncomputable section
open MeasureTheory Set Filter Truncation PointCount
open scoped Classical
namespace FiniteBorsuk.Height

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem unit_integrable {X : Type} [MeasurableSpace X]
    {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable f m := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h x).1]
    exact (h x).2

def success (f : Ω → ℝ) : Set Ω := {ω | 1/1000000 ≤ f ω}

/-- The only one-dimensional inequality needed on unsuccessful draws. -/
theorem avg_truncate {f : Ω → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1)
    {b : ℝ} (hb : 1 / 1000000 ≤ b)
    (small : ν.real (success f) ≤ 502 / 1000) :
    (∫ ω, min (f ω) b ∂ν) ≤ b * (502/1000) + 498 / 1000000000 := by
  have m : MeasurableSet (success f) := measurableSet_le measurable_const hf
  let e : ℝ := 1 / 1000000
  let I := (success f).indicator (fun _ => b - e)
  have hi : Integrable I ν := (integrable_const _).indicator m
  have hm : Integrable (fun ω => min (f ω) b) ν :=
    unit_integrable (hf.min measurable_const) (fun x =>
      ⟨le_min (h x).1 (le_trans (by norm_num) hb),(min_le_left _ _).trans (h x).2⟩)
  have hle : ∀ ω, min (f ω) b ≤ I ω + e := by
    intro ω
    by_cases hω : ω ∈ success f
    · simp only [I,indicator_of_mem hω,sub_add_cancel,min_le_right]
    · rw [show I ω = 0 from indicator_of_notMem hω _,zero_add]
      exact (min_le_left _ _).trans (le_of_not_ge hω)
  have eq : (∫ ω, I ω ∂ν) = ν.real (success f) * (b-e) :=
    integral_indicator_const _ m
  refine (integral_mono hm (hi.add (integrable_const e)) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const e), eq, integral_const, probReal_univ, one_smul]
  have hl := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hb)
  unfold e
  linarith

theorem shifted_integrable {U : Set Space} [IsFiniteMeasure (volume.restrict U)]
    {z : Ω → Space} {f : Space → Ω → ℝ} (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    {b : ℝ} (hb : 0 ≤ b) :
    Integrable (Function.uncurry (fun x ω => min (f (x + z ω) ω) b))
      ((volume.restrict U).prod ν) := by
    apply unit_integrable ((hf.comp ((measurable_fst.add (hz.comp measurable_snd)).prodMk
      measurable_snd)).min measurable_const)
    intro p
    exact ⟨le_min (h _ _).1 hb,(min_le_left _ _).trans (h _ _).2⟩

/-- Averages on eligible centers take at most the untruncated cell mass.
The translation hypothesis is just geometric containment in the old cell. -/
theorem average_fubini {U D : Set Space} (hU : volume U ≠ ⊤) (hD : volume D ≠ ⊤)
    (z : Ω → Space) (f : Space → Ω → ℝ) (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    (inside : ∀ᵐ ω ∂ν, ∀ x ∈ U, x + z ω ∈ D) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in U, ∫ ω, min (f (x + z ω) ω) b ∂ν) ≤
      ∫ ω, ∫ x in D, f x ω ∂volume ∂ν := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD
  have mint : Integrable (Function.uncurry f) ((volume.restrict D).prod ν) :=
    unit_integrable hf (fun p => h p.1 p.2)
  have shifted : Integrable (Function.uncurry (fun x ω => min (f (x + z ω) ω) b))
      ((volume.restrict U).prod ν) := shifted_integrable hz hf h hb
  rw [integral_integral_swap shifted]
  apply integral_mono_ae shifted.integral_prod_right mint.integral_prod_right
  filter_upwards [inside] with ω hω
  have m : Measurable (fun x => f x ω) := hf.comp (measurable_id.prodMk measurable_const)
  have mt : Measurable (fun x => f (x + z ω) ω) := m.comp (measurable_id.add measurable_const)
  have ht : IntegrableOn (fun x => f (x + z ω) ω) U :=
    unit_integrable mt (fun _ => h _ _)
  have hmin : IntegrableOn (fun x => min (f (x + z ω) ω) b) U :=
    unit_integrable (mt.min measurable_const) (fun _ =>
      ⟨le_min (h _ _).1 hb,(min_le_left _ _).trans (h _ _).2⟩)
  refine (integral_mono hmin ht (fun _ => min_le_left _ _)).trans ?_
  have emb : MeasurableEmbedding (fun x => x + z ω) :=
    (Homeomorph.addRight (z ω)).measurableEmbedding
  rw [← (measurePreserving_add_right volume (z ω)).setIntegral_image_emb emb (fun x => f x ω)]
  apply setIntegral_mono_set (unit_integrable m (fun x => h x ω))
    (Eventually.of_forall fun x => (h x ω).1)
  exact Eventually.of_forall fun _ ⟨x,hx,he⟩ => he ▸ hω x hx

/-- Pointwise probability of success, as a function of the center. -/
def rate (ν : Measure Ω) (z : Ω → Space) (f : Space → Ω → ℝ) (x : Space) :=
  ν.real (success (fun ω => f (x + z ω) ω))

theorem rate_measurable {f : Space → Ω → ℝ} {z : Ω → Space} (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) : Measurable (rate ν z f) := by
  let A : Set (Space × Ω) := {p | 1/1000000 ≤ f (p.1 + z p.2) p.2}
  have hm : MeasurableSet A := measurableSet_le measurable_const
    (hf.comp ((measurable_fst.add (hz.comp measurable_snd)).prodMk measurable_snd))
  exact (measurable_measure_prodMk_left (ν := ν) hm).ennreal_toReal

end FiniteBorsuk.Height
