import FiniteBorsuk.HeightAverages
import FiniteBorsuk.HeightMoving

/-!
The local experiment of Section 7.1. The finite type indexes parameters
in one prefix. The spatial noise is uniform on the open ball of radius s.
-/
noncomputable section
open MeasureTheory Set Metric ProbabilityTheory Filter
open scoped ENNReal Classical
namespace FiniteBorsuk.Height

def displacement (s : ℝ) : Measure Space :=
  (volume (ball (0 : Space) s))⁻¹ • volume.restrict (ball 0 s)

theorem displacement_prob {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (displacement s) := by
  constructor
  rw [displacement,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume 0 hs).ne'
    (measure_ne_top_of_subset ball_subset_closedBall (isCompact_closedBall _ _).measure_ne_top)

theorem displacement_shift {A : Set Space} (m : MeasurableSet A) (x : Space) (s : ℝ) :
    (displacement s).real ((fun z => x + z) ⁻¹' A) =
      (volume.real (ball (0:Space) s))⁻¹ * volume.real (A ∩ ball x s) := by
  have h : ((fun z => x + z) ⁻¹' A) ∩ ball 0 s =
      ((fun z => x + z) ⁻¹' (A ∩ ball x s)) := by
    ext z
    simp [mem_ball,dist_eq_norm]
  have hp : MeasurableSet ((fun z : Space => x + z) ⁻¹' A) :=
    (measurable_const.add measurable_id) m
  rw [Measure.real,displacement,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hp,h,
    measure_preimage_add, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def draw (ι : Type) [MeasurableSpace ι] (s : ℝ) : Measure (ι × Space) :=
  (uniformOn (univ : Set ι)).prod (displacement s)

omit [MeasurableSingletonClass ι] in
theorem draw_prob [Nonempty ι] {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (draw ι s) := by
  have := displacement_prob hs
  unfold draw
  infer_instance

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem draw_inside {s : ℝ} (hs : 0 < s) :
    ∀ᵐ p ∂draw ι s, p.2 ∈ ball (0 : Space) s := by
  have := displacement_prob hs
  have hd : ∀ᵐ z ∂displacement s, z ∈ ball (0 : Space) s := by
    rw [ae_iff]
    change (displacement s) (ball (0:Space) s)ᶜ = 0
    rw [displacement,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply isOpen_ball.measurableSet.compl]
    simp
  exact Measure.quasiMeasurePreserving_snd.ae hd

theorem uniform_avg (f : ι → ℝ) :
    (∫ i, f i ∂uniformOn Set.univ) = (∑ i, f i) / Fintype.card ι := by
  have he : (uniformOn Set.univ : Measure ι) =
      (Fintype.card ι : ENNReal)⁻¹ • Measure.count := by
    ext s _
    rw [uniformOn_univ,Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [he,integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

def spatial (f : Space → ι → ℝ) (x : Space) (p : ι × Space) : ℝ := f x p.1
def high (f : Space → ι → ℝ) (i : ι) := {x | 1/1000000 ≤ f x i}

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem high_measurable {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f)) (i : ι) :
    MeasurableSet (high f i) :=
  measurableSet_le measurable_const (hf.comp (measurable_id.prodMk measurable_const))

theorem draw_rate [Nonempty ι] {s : ℝ} (hs : 0 < s) {f : Space → ι → ℝ}
    (hf : Measurable (Function.uncurry f)) (x : Space) :
    rate (draw ι s) Prod.snd (spatial f) x =
      (∑ i, (volume.real (ball (0:Space) s))⁻¹ * volume.real (high f i ∩ ball x s)) /
        Fintype.card ι := by
  have := displacement_prob hs
  have hp : IsProbabilityMeasure (draw ι s) := draw_prob hs
  let A : Set (ι × Space) := {p | 1/1000000 ≤ f (x + p.2) p.1}
  have hm : MeasurableSet A := measurableSet_le measurable_const
    (hf.comp ((measurable_const.add measurable_snd).prodMk measurable_fst))
  have hi : Integrable (A.indicator (1 : ι × Space → ℝ)) (draw ι s) :=
    (integrable_const 1).indicator hm
  change (draw ι s).real A = _
  rw [← integral_indicator_one hm,draw,integral_prod _ hi,uniform_avg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have m : MeasurableSet ((fun z : Space => x + z) ⁻¹' high f i) :=
    (measurable_const.add measurable_id) (high_measurable hf i)
  rw [← displacement_shift (high_measurable hf i) x s,
    ← integral_indicator_one m]
  rfl

theorem continuous_rate [Nonempty ι] {s : ℝ} (hs : 0 < s) {f : Space → ι → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Continuous (rate (draw ι s) Prod.snd (spatial f)) := by
  simp_rw [funext (draw_rate hs hf)]
  exact (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_moving_ball (high f i) hs.le)).div_const _

end FiniteBorsuk.Height
