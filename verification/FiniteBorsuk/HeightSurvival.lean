import FiniteBorsuk.HeightPrincipal
import FiniteBorsuk.HeightGate

/-! Incidence of the cell means and the cost of undoing the projection. -/
noncomputable section
open Set Metric MeasureTheory Configuration PointCount SieveData Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height

def pairMass (μ : Measure (Space × Space)) (u v : Space → ℝ) :=
  ∫ z, u z.1 * v z.2 ∂μ

theorem pair_integrable {μ : Measure (Space × Space)} [IsFiniteMeasure μ]
    {u v : Space → ℝ} (mu : Measurable u) (mv : Measurable v) {c : ℝ}
    (hu : ∀ z, u z ∈ Icc 0 c) (hv : ∀ z, v z ∈ Icc 0 c) :
    Integrable (fun z => u z.1 * v z.2) μ := by
  refine Integrable.of_bound
    ((mu.comp measurable_fst).mul (mv.comp measurable_snd)).aestronglyMeasurable (c*c)
    (Filter.Eventually.of_forall fun z => ?_)
  change ‖u z.1 * v z.2‖ ≤ c*c
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hu z.1).1 (hv z.2).1)]
  exact mul_le_mul (hu _).2 (hv _).2 (hv _).1 ((hu z.1).1.trans (hu z.1).2)

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {i : ℕ} (d : ι → Mass (i+1))

def projected (z : Space) (a : ι) := (d a).density z

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem Thin.averaged_event {x z : Space} (hx : x ∈ core (r i)) (hz : z ∈ ball x (s i))
    (a : ι) : averaged x (d a) z =
      (high (projected d) a).indicator (fun _ => epsilon) z := by
  rw [averaged,indicator_of_mem (in_patch (small_ball_core hx) hz)]
  exact if_congr (Iff.rfl) rfl rfl

variable {x y : Space} (p : Slices x y (s i))
  (μ : Measure (Space × Space)) [IsFiniteMeasure μ]

theorem projected_pair (le : p.Λ ≤ μ) (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (hd : Measurable (Function.uncurry (projected d))) (a b : ι) :
    epsilon^2 * p.Λ.real (high (projected d) a ×ˢ high (projected d) b) ≤
      pairMass μ (Thin.averaged x (d a)) (Thin.averaged y (d b)) := by
  have := p.finite
  have hi := pair_integrable (μ := μ) (Thin.averaged_meas x (d a)) (Thin.averaged_meas y (d b))
    (Thin.averaged_le _ _) (Thin.averaged_le _ _)
  refine le_trans ?_ (integral_mono_measure le (Filter.Eventually.of_forall fun z =>
    mul_nonneg (Thin.averaged_le _ _ z.1).1 (Thin.averaged_le _ _ z.2).1) hi)
  rw [mul_comm,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator ((high_measurable hd a).prod (high_measurable hd b))]
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [p.support] with z hz
  rw [Thin.averaged_event d hx hz.1,Thin.averaged_event d hy hz.2.1]
  by_cases h : z.1 ∈ high (projected d) a <;> by_cases k : z.2 ∈ high (projected d) b <;>
    simp [Set.indicator,h,k,sq]

theorem survival (law : Coupling ι) (le : p.Λ ≤ μ)
    (hd : Measurable (Function.uncurry (projected d)))
    (hx : x ∈ goodCenters i (projected d)) (hy : y ∈ goodCenters i (projected d))
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    law.lam * (45/10^18) * s i ^ 17 ≤
      law.total (fun a b => pairMass μ (Thin.averaged x (d a)) (Thin.averaged y (d b))) := by
  have t := law.mono (projected_pair d p μ le (test_goodCenters hd hx).1
    (test_goodCenters hd hy).1 hd)
  rw [law.total_mul] at t
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
    (high_pairs law p hd hx hy hne ho) (sq_nonneg epsilon)) t)
  unfold epsilon
  exact le_of_eq (by ring)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem undo_projection (law : Coupling ι) (a b : ι → ι → ℝ)
    (lower : law.lam * (45/10^18) * s i ^ 17 ≤ law.total b)
    (cost : ∀ u v, b u v - 4000 * r (i+1) * epsilon * s i ^ 15 ≤ a u v) :
    law.lam * (41/10^18) * s i ^ 17 ≤ law.total a := by
  have t := law.mono cost
  rw [law.total_const_sub] at t
  refine le_trans ?_ (le_trans (sub_le_sub lower le_rfl) t)
  rw [fine_step]
  unfold epsilon
  exact le_of_eq (by ring)

end FiniteBorsuk.Height
