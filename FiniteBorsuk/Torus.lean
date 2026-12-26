module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exact integer incidence counts before dissecting the torus

Take d = Fin 1, Fin 4 or a basis index for the scalar, quaternionic or
matrix applications. This computation uses every ordered selected pair.
-/

@[expose] public section
noncomputable section
open MeasureTheory UnitAddTorus

namespace FiniteBorsuk.Torus

-- Use the same normalized Haar measure as Mathlib.Analysis.Fourier.AddCircleMulti.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {d ι : Type*} [Fintype d]

theorem character_average (w : d → ℤ) :
    (∫ θ : UnitAddTorus d, mFourier w θ) = if w = 0 then (1 : ℂ) else 0 := by
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add,
    neg_zero, add_zero, zero_add, eq_comm (a := (0 : d → ℤ))] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier) (0 : d → ℤ) w

def exponentialSum (F : ι → ι → d → ℤ) (s : Finset ι) (θ : UnitAddTorus d) : ℂ :=
  ∑ p ∈ s ×ˢ s, mFourier (F p.1 p.2) θ

theorem count (F : ι → ι → d → ℤ) (s : Finset ι) :
    (∫ θ : UnitAddTorus d, exponentialSum F s θ) =
    (((s ×ˢ s).filter fun p => F p.1 p.2 = 0).card : ℂ) := by
  unfold exponentialSum
  rw [integral_finsetSum]
  · simp_rw [character_average]
    simp
  · intro p _
    exact (mFourier _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem independent (F : ι → ι → d → ℤ) (s : Finset ι)
    (hind : ∀ i ∈ s, ∀ j ∈ s, F i j ≠ 0) :
    (∫ θ : UnitAddTorus d, exponentialSum F s θ) = 0 := by
  rw [count]
  have he : ((s ×ˢ s).filter fun p => F p.1 p.2 = 0) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h, hz⟩ := Finset.mem_filter.mp hp
    exact hind p.1 (Finset.mem_product.mp h).1 p.2 (Finset.mem_product.mp h).2 hz
  simp [he]

theorem independent_re (F : ι → ι → d → ℤ) (s : Finset ι)
    (hind : ∀ i ∈ s, ∀ j ∈ s, F i j ≠ 0) :
    (∫ θ : UnitAddTorus d, (exponentialSum F s θ).re) = 0 := by
  have hi : Integrable (exponentialSum F s) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ (fun p _ => (mFourier _).continuous)
  change (∫ θ : UnitAddTorus d, RCLike.re (exponentialSum F s θ)) = 0
  rw [integral_re hi, independent F s hind, map_zero]

end FiniteBorsuk.Torus
