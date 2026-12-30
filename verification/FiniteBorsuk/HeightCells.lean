import FiniteBorsuk.HeightAverages

/-! From local probability estimates to the finite cell sums of Section 7.1. -/

noncomputable section
open MeasureTheory Set Filter Truncation PointCount
open scoped Classical
namespace FiniteBorsuk.Height

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

def goodSet (ν : Measure Ω) (U : Set Space) (z : Ω → Space) (f : Space → Ω → ℝ) :=
  U ∩ {x | 502 / 1000 ≤ rate ν z f x}

theorem goodSet_measurable {U : Set Space} (mU : MeasurableSet U)
    {f : Space → Ω → ℝ} {z : Ω → Space} (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) : MeasurableSet (goodSet ν U z f) :=
  mU.inter (measurableSet_le measurable_const (rate_measurable hz hf))

def cell (ν : Measure Ω) (U D : Set Space) (z : Ω → Space) (f : Space → Ω → ℝ)
    (i : ℕ) : Cells.Cell ℝ :=
  let raw := ∫ ω, ∫ x in D, f x ω ∂volume ∂ν
  let good := volume.real (goodSet ν U z f)
  ⟨volume.real D,raw,min raw (c i * volume.real D),good,
    502 / 1000 * (volume.real D - good),∫ x in U, ∫ ω, min (f (x + z ω) ω) (c (i+1)) ∂ν⟩

theorem cell_bounds {U D : Set Space} (mU : MeasurableSet U)
    (sub : U ⊆ D) (hD : volume D ≠ ⊤)
    {z : Ω → Space} {f : Space → Ω → ℝ} (hz : Measurable z)
    (hf : Measurable (Function.uncurry f)) (h : ∀ x ω, f x ω ∈ Icc (0:ℝ) 1)
    (inside : ∀ᵐ ω ∂ν, ∀ x ∈ U, x + z ω ∈ D) {i : ℕ} (hi : i < 16) :
    Cells.Bounds i (cell ν U D z f i) := by
  have hU := measure_ne_top_of_subset sub hD
  have floor : (1:ℝ)/1000000 ≤ c (i+1) := floor_bound _
  have pos : (0:ℝ) ≤ c (i+1) := (by norm_num : (0:ℝ) ≤ 1/1000000).trans floor
  refine ⟨?_,measureReal_nonneg,average_fubini hU hD z f hz hf h inside pos,le_rfl,?_⟩
  · simp only [cell]
    exact (le_total _ _).imp (fun h => le_min le_rfl h) (fun h => le_min h le_rfl)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  let G := goodSet ν U z f
  have mg : MeasurableSet G := goodSet_measurable mU hz hf
  let b : ℝ := c (i+1)
  let a : ℝ := c i
  have rec_eq : a = b * (502/1000) + 498 / 1000000000 := by
    dsimp only [a,b,c]
    rw [show 16 - i = (16 - (i + 1)) + 1 by omega, threshold]
    ring
  let A := fun x ω => min (f (x + z ω) ω) b
  let I := G.indicator (fun _ => b - a)
  have hI : IntegrableOn I U := (integrable_const _).indicator mg
  have hA : Integrable (Function.uncurry A) ((volume.restrict U).prod ν) :=
    shifted_integrable hz hf h pos
  have maj : ∀ᵐ x ∂volume.restrict U, (∫ ω, A x ω ∂ν) ≤ I x + a := by
    filter_upwards [ae_restrict_mem mU,hA.prod_right_ae] with x hx hx'
    by_cases hg : x ∈ G
    · rw [show I x = b - a from indicator_of_mem hg _, sub_add_cancel]
      calc
        _ ≤ ∫ _ω, b ∂ν := integral_mono hx' (integrable_const b) (fun _ => min_le_right _ _)
        _ = b := by simp
    · rw [show I x = 0 from indicator_of_notMem hg _,zero_add,rec_eq]
      refine avg_truncate (hf.comp ((measurable_const.add hz).prodMk measurable_id))
        (fun ω => h _ ω) floor ?_
      exact le_of_not_ge (fun hh => hg ⟨hx,hh⟩)
  have bound := integral_mono_ae hA.integral_prod_left
    (hI.add (integrable_const a)) maj
  have eq : (∫ x in U, I x) = volume.real G * (b-a) := by
    rw [show I = G.indicator (fun _ => b - a) from rfl,integral_indicator_const _ mg,
      measureReal_restrict_apply mg, inter_eq_self_of_subset_left (show G ⊆ U from inter_subset_left)]
    rfl
  simp only [Pi.add_apply] at bound
  rw [integral_add hI (integrable_const a),eq,setIntegral_const,smul_eq_mul] at bound
  have pos' : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 1/1000000).trans (floor_bound _)
  refine bound.trans ?_
  change volume.real G * (b - a) + volume.real U * a ≤ b * (volume.real G + _) + _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (measureReal_mono sub hD) pos')).trans ?_
  change _ ≤ b * (volume.real G + 502 / 1000 * (volume.real D - volume.real G)) +
    (volume.real D - volume.real G - 502 / 1000 * (volume.real D - volume.real G)) / 1000000
  rw [rec_eq]
  ring_nf
  exact le_rfl

end FiniteBorsuk.Height
