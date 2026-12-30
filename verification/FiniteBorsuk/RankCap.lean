import FiniteBorsuk.RankCapReal
import FiniteBorsuk.RankCapCover

/-!
# Rank-one cap theorem

The real two-family inequality is `R.bound`, and `bound` works over
both ℂ and ℍ. The measurable sets are on unit spheres. A family of
right lines is tested by its full preimage there.

The corollaries below take pointwise avoidance as input and need
no choice of reference frame. The incidence-zero versions are
`R.single`, `single`, `complex_single`, `QuaternionCap.quaternion_single`
and `complex_cover`.
-/

noncomputable section
open MeasureTheory ShadowVerification ShadowVerification.Spherical
open scoped RealInnerProductSpace
namespace FiniteBorsuk.RankCap

variable {n : ℕ} [NeZero n]

namespace R

/-- Real single-family theorem, including the equality case. -/
theorem single_of_avoids (μ : Measure (V n)) [μ.IsAddHaarMeasure] (hn : 3 ≤ n)
    (A : Set (S n)) (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, ⟪(x:V n),(y:V n)⟫ ≠ 0) :
    area μ A ≤ B (n-2) (1/2) ∧
      (area μ A = B (n-2) (1/2) → ∃ e : S n, A =ᵐ[probability μ] cap e (1/2)) := by
  have hd : 1 < Module.finrank ℝ (V n) := by simp only [V,finrank_euclideanSpace_fin]; omega
  obtain ⟨a,b,hab⟩ := OrthogonalIncidence.exists_orthogonal_pair hd
  apply single μ hn a b hab A hA
  have h : ∀ᵐ z ∂OrthogonalIncidence.measure a b, z ∉ A ×ˢ A := by
    filter_upwards [OrthogonalIncidence.orthogonal_ae a b hab] with z hz
    exact fun h => hi _ h.1 _ h.2 hz
  simpa only [not_not] using! ae_iff.mp h

end R

variable [Fact (3 ≤ n)]

/-- Complex and quaternionic single-family theorem, including rigidity. -/
theorem single_of_avoids {K : Type} [NormedDivisionRing K] [StarRing K]
    [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
    [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K]
    (A : Set (U K n)) (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) :
    (angular K n).real A ≤ (params K n).B (1/2) ∧
      ((angular K n).real A = (params K n).B (1/2) →
        ∃ e : U K n, A =ᵐ[angular K n] {x | 1/2 < ‖H e.val x.val‖^2}) := by
  let b := axis K (0:Fin n)
  obtain ⟨a,hab⟩ := perp_exists b
  exact single a b hab A hA (null_of_avoid a b hab A A hi)

/-- A conull measurable complex cover needs at least 2^(n-1)+1 members. -/
theorem complex_cover_of_avoids {ι : Type} [Fintype ι]
    (A : ι → Set (U ℂ n)) (hm : ∀ i, MeasurableSet (A i))
    (hA : ∀ᵐ x ∂angular ℂ n, ∃ i, x ∈ A i)
    (hi : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, H x.val y.val ≠ 0) :
    2^(n-1) < Fintype.card ι := by
  let b := axis ℂ (0:Fin n)
  obtain ⟨a,hab⟩ := perp_exists b
  exact complex_cover a b hab A hm hA (fun i => null_of_avoid a b hab _ _ (hi i))

end FiniteBorsuk.RankCap
