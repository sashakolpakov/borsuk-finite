module

public import FiniteBorsuk.MatrixObserved
public import FiniteBorsuk.MatrixFourierDensity
public import FiniteBorsuk.MatrixFrequencyAverage

/-!
# The integrated cosine kernel as a density at zero

The marked observation law is positive. Its complex transform has a
uniform integrable majorant by the two exposed rows. Fourier inversion
identifies the real score with the limiting normalized mass of small
balls, so positivity holds for arbitrary bounded measurable marks.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ h D : ℕ} (M : Equations k h) (A : Domain k ℓ) (R : ℝ)
    [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]
    (hh : 0 < h) (hp : Pivots (realFamily M) D) (hD : 0 < D) (hℓ : 2*h < ℓ)
    (hR : 0 < R) (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)

local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

include hh hp hD hℓ hR he

theorem scorePair_limit (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) :
    Tendsto (fun t : ℝ => (observed M R f g).real (closedBall 0 t) /
      volume.real (closedBall (0 : Fin h → ℝ) t)) (𝓝[>] 0)
      (𝓝 (Slices.scorePair σ₀ volume (cosine M R) f g)) := by
  have hfin := observed_finite M R f g hf hg uf ug
  have hi := boxTransform_integrable M A R hh hp hD hℓ hR he f g hf hg uf ug
  have hs : Slices.scorePair σ₀ volume (cosine M R) f g =
      (∫ β, boxTransform M R f g β).re := by
    refine Eq.trans ?_ (integral_re hi)
    exact integral_congr_ae (Eventually.of_forall fun β =>
      (boxTransform_re M R f g hf hg uf ug β).symm)
  have ht := fourier_density (observed M R f g) (by
    simp_rw [observed_wave M R f g hf hg uf ug]
    exact hi)
  rw [hs]
  simpa only [observed_wave M R f g hf hg uf ug] using ht

theorem real_control : Nonempty (Slices.Control σ₀ volume (cosine M R)) := by
  obtain ⟨B,hB,hb⟩ := boxTransform_majorant M A R hh hp hD hℓ hR he
  refine ⟨⟨Complex.continuous_re.measurable.comp (boxWave_continuous M R).measurable,
    cosine_bound M R, B, hB, ?_, ?_⟩⟩
  · intro f g hf hg uf ug β
    rw [Slices.form, ← boxTransform_re M R f g hf hg uf ug, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb f g hf hg uf ug β)
  · intro f g hf hg uf ug
    exact ge_of_tendsto (scorePair_limit M A R hh hp hD hℓ hR he f g hf hg uf ug)
      (Eventually.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)

end FiniteBorsuk.MatrixModel.Pivot.Mesh
