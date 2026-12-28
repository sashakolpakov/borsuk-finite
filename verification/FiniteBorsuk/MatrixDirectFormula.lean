module

public import FiniteBorsuk.MatrixProjection
public import FiniteBorsuk.MatrixFrequencyAverage

/-!
# The marked transform at a fixed congruence level

The cutoff integral equals an average of the real transforms at
the two endpoints. The normalization of the arithmetic law is one.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Split
attribute [local instance] boolMetric stateMetric stateMeas baseMetric baseMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ h b : ℕ} {A : Domain k ℓ}
    (D : Layout k ℓ b) (hA : A.residues = D.residues) (R : ℝ)
    (M : Equations k h) (P : ProbabilityMeasure (Marked k ℓ))


local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

theorem direct_formula [IsProbabilityMeasure σ₀] (hR : 0 < R)
    (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)
    (H : Slices.Control σ₀ volume (cosine M R))
    (hp : (P.map Prod.fst : Measure (State k ℓ)) =
      ((law k b).prod σ₀).map ((D.encoder hA).point R))
    (hi : Integrable (pair (kernel M ℓ) P) (spectral h)) (j : ℕ) :
    (∫ a, Slices.total (sectionMark D hA R P) σ₀ volume (cosine M R) a
        ∂coupling (law k b) (incidence M b 1 j)) =
      ∫ z, (cutoff h j).indicator (pair (kernel M ℓ) P) z ∂spectral h := by
  rw [Characters.spectral_sum j _ hi, incidence_integral _ _ zero_lt_one, one_mul]
  simp_rw [pair_projection D hA R M P hR he hp j]
  rw [integral_const_mul, H.swap]
  rfl

end FiniteBorsuk.MatrixModel.Pivot.Mesh
