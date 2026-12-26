module

public import FiniteBorsuk.MatrixDamping
public import FiniteBorsuk.MatrixPenalty
public import FiniteBorsuk.MatrixOrders
public import FiniteBorsuk.MatrixDetMoments
public import FiniteBorsuk.MatrixTaylor
public import FiniteBorsuk.MatrixHeatPositive
public import FiniteBorsuk.MatrixHeat

/-!
# Exponential smallness from the two Gaussian transforms

The projection Z includes the factor √r. Its squared norm is bounded
away from zero on the selected pair space. The hypotheses on its
Fourier transform and real exponential moments are pointwise in a
single frequency. No bound on the mass of the selected pairs is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


variable {X : Type*} [MeasurableSpace X] {k h r ℓ J : ℕ}

/-- The gap annihilates the first J Taylor coefficients of the heat integral. -/
theorem negative_moment (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z)
    {a : ℝ} (ha : 0 < a) (hg : ∀ᵐ p ∂μ, a ≤ ∑ i, Z p i ^ 2)
    (hr : 0 < r) (ord : Orders h (r*ℓ) J)
    (hs : ∀ v, Spectrum k r ℓ (∑ i, v i ^ 2) (phase μ Z v)) :
    (∫ p, exp (-(∑ i, Z p i ^ 2) / (4 * (J / 32 : ℝ))) ∂μ) ≤ exp (-(J:ℝ)) := by
  have hj := ord.large
  have hj' : 0 < J := by omega
  have hh := ord.dimension
  let x (v : Fin h → ℝ) := ∑ i, v i ^ 2
  have hx : ∀ v, 0 ≤ x v := fun v => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : Measurable x := by unfold x; fun_prop
  have hi := moment_bounds hr ord.lower (show h ≤ J by omega)
    (continuous_phase μ Z hZ).measurable hs
  have hf : ∀ j : ℕ, Tendsto (fun z : ℝ =>
      (∫ v, phase μ Z v * (exp (-z * x v) : ℂ)) / (z : ℂ)^j) (𝓝[>] 0) (𝓝 0) := by
    intro j
    refine (gap_flat μ ha hg h j).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp only [x]
    rw [heat_identity μ Z hZ (show 0 < z from hz)]
  have hz : (0:ℝ) < J/32 := by positivity
  have he := laplace_bound (J := J) hx hm (fun j hj => (hi j hj).1)
    (fun j hj => (hi j hj).2) hf hz
  dsimp only [x] at he
  rw [heat_identity μ Z hZ hz, Complex.norm_real, Real.norm_eq_abs] at he
  apply damped_decay hj' ord.cost
  exact (le_abs_self _).trans he

/-- The characteristic function and the real moment generating function
together force an exponential bound on the restricted pair mass. -/
theorem pair_decay (μ : Measure X) [IsFiniteMeasure μ]
    (Z : X → Fin h → ℝ) (hZ : Measurable Z)
    {a : ℝ} (ha : 0 < a) (hg : ∀ᵐ p ∂μ, a ≤ ∑ i, Z p i ^ 2)
    (hr : 0 < r) (ord : Orders h (r*ℓ) J)
    (hs : ∀ v, Spectrum k r ℓ (∑ i, v i ^ 2) (phase μ Z v))
    (hmg : ∀ v : Fin h → ℝ, Integrable (fun p => exp (∑ i, v i * Z p i)) μ ∧
      (∫ p, exp (∑ i, v i * Z p i) ∂μ) ≤ exp ((r * (ℓ:ℝ)) * ∑ i, v i ^ 2)) :
    μ.real Set.univ ≤ exp (-(J/16384)) := by
  have hj := ord.large
  have hlo := ord.lower
  have hN : (0:ℝ) < (r:ℝ)*ℓ := by exact_mod_cast (show 0 < r*ℓ by omega)
  exact two_moments μ (w := fun p => ∑ i, Z p i ^ 2) (by fun_prop)
    (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ord.large ord.dimension hN (by exact_mod_cast ord.upper)
    (negative_moment μ Z hZ ha hg hr ord hs)
    (positive_moment μ Z hZ hN hmg)

/-- One absolute rate for all sufficiently large parameters. -/
def rate : ℝ := 1 / 1048576

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem unpair {m : ℝ} (o : Orders h (r*ℓ) J)
    (hb : m * m ≤ exp (-(J/16384))) :
    m ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
  have hn : (r:ℝ)*ℓ ≤ 32*J := by exact_mod_cast o.upper
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  rw [sq, sq, ← exp_add]
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  unfold rate
  linarith

end FiniteBorsuk.MatrixModel.Gauss
