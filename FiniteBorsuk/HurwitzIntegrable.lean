module

public import FiniteBorsuk.HurwitzSeries
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The two integrable majorants on frequency space

The first estimate may have a constant depending on the cylinder.
The second estimate includes the residue densities. These are the
integrability requirements for the two limit operations. Obtaining the
pointwise operator estimates for the empirical kernels is separate.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open scoped Quaternion
open MeasureTheory

abbrev Arch := EuclideanSpace ℝ (Fin 4)

theorem arch_integrable {n : ℕ} (hn : 5 ≤ n) :
    Integrable (fun t : Arch => ((1+‖t‖)^(2*n))⁻¹) volume := by
  have h : (Module.finrank ℝ Arch : ℝ) < ((2*n : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show 4 < 2*n by omega)
  have hg := integrable_one_add_norm (μ := (volume : Measure Arch)) h
  apply hg.congr
  filter_upwards with x
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

namespace Family
variable {ι : Type*} (F : Family ι)

lemma minor_le_major (n : ℕ) (i : ι) : (‖F.a i‖^(2*n))⁻¹ ≤ F.major n i := by
  have hq : 1 ≤ F.q i := (order_bound (F.integral_a i) (F.integral_b i) (F.nonzero i)).1
  have hs : 1 ≤ Real.sqrt (F.q i) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1:ℝ) ≤ F.q i by exact_mod_cast hq)
  have hc : (1:ℝ) ≤ F.c i := by exact_mod_cast (show 1 ≤ F.c i from F.content_pos i)
  rw [← one_div,major]
  exact div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs) hc) (by positivity)

theorem summable_minor {n : ℕ} (hn : 5 ≤ n) :
    Summable (fun i => (‖F.a i‖^(2*n))⁻¹) :=
  Summable.of_nonneg_of_le (by intros; positivity) (F.minor_le_major n) (F.summable_major hn)

def majorant (C : ℝ) (n : ℕ) (z : ι × Arch) : ℝ :=
  C * (F.major n z.1 * ((1 + ‖z.2‖)^(2*n))⁻¹)

def minorArcBound (C : ℝ) (n : ℕ) (z : ι × Arch) : ℝ :=
  C * ((‖F.a z.1‖ * (1 + ‖z.2‖))^(2*n))⁻¹

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem major_integrable {n : ℕ} (hn : 5 ≤ n) (C : ℝ) :
    Integrable (F.majorant C n) (Measure.count.prod volume) := by
  have h : Integrable (F.major n) Measure.count := by
    apply integrable_count_iff.mpr
    exact (F.summable_major hn).congr fun i =>
      (Real.norm_of_nonneg (F.major_nonneg n i)).symm
  exact (h.mul_prod (arch_integrable hn)).const_mul C

theorem minor_integrable {n : ℕ} (hn : 5 ≤ n) (C : ℝ) :
    Integrable (F.minorArcBound C n) (Measure.count.prod volume) := by
  have h : Integrable (fun i => (‖F.a i‖^(2*n))⁻¹) Measure.count := by
    apply integrable_count_iff.mpr
    exact (F.summable_minor hn).congr fun i =>
      (Real.norm_of_nonneg (by positivity)).symm
  unfold minorArcBound
  simpa only [mul_pow,mul_inv] using (h.mul_prod (arch_integrable hn)).const_mul C

end Family
end FiniteBorsuk.Hurwitz
