import FiniteBorsuk.RankCapColumnSum
import FiniteBorsuk.RankCapOrbit
import FiniteBorsuk.RankCapLogFlow
import FiniteBorsuk.HurwitzScalar

/-!
# Variations of the tilted objective

The two area curves are normalized on the whole real sphere.
Opposite generators preserve the scalar incidence relation.
-/

noncomputable section

open MeasureTheory Set Filter Topology ShadowVerification
open ShadowVerification.Spherical ShadowVerification.Projective
open scoped RealInnerProductSpace Quaternion

namespace FiniteBorsuk.RankCap


variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "Op" => (E →L[ℝ] E)
local notation "σ" => angular K n


variable [Fact (3 ≤ n)]
local notation "d₀" => (Module.finrank ℝ E : ℝ)

theorem column_symm (e v x y : E) :
    ⟪column e v x,y⟫ = ⟪x,column e v y⟫ := by
  rw [← hreal, ← hreal,column_hermitian]

theorem neg_column_symm (e v x y : E) :
    ⟪(-column e v) x,y⟫ = ⟪x,(-column e v) y⟫ := by
  rw [neg_apply,neg_apply,inner_neg_left,inner_neg_right,column_symm]

private theorem raw_first (A : Set S) (e v : E) :
    firstMomentVariation σ A d₀ (column e v) = -d₀ * ⟪v,moment A e⟫ := by
  rw [moment_coeff,firstMomentVariation,integral_const_mul]

private theorem neg_first (A : Set S) (e v : E) :
    firstMomentVariation σ A d₀ (-column e v) = d₀ * ⟪v,moment A e⟫ := by
  simp only [firstMomentVariation,neg_apply,inner_neg_right,neg_mul_neg,
    moment_coeff,integral_const_mul]

private theorem raw_second (A : Set S) (e v : E) :
    secondMomentVariation σ A d₀ (column e v) = unscaled A e v := by
  unfold secondMomentVariation unscaled
  simp only [← column_symm e v _ (column e v _),real_inner_self_eq_norm_sq]

private theorem neg_second (A : Set S) (e v : E) :
    secondMomentVariation σ A d₀ (-column e v) = unscaled A e v := by
  rw [← raw_second]
  simp only [secondMomentVariation,neg_apply,inner_neg_right,neg_sq,map_neg,neg_neg]

theorem area_first {A : Set S} (hA : MeasurableSet A) (e v : E) :
    deriv (areaCurve A (column e v)) 0 = slope A e v := by
  unfold areaCurve
  rw [(exponential_area_hasDeriv_zero volume _ A hA).deriv]
  change firstMomentVariation σ A d₀ _ - (σ).real A *
    firstMomentVariation σ univ d₀ _ = _
  rw [raw_first,raw_first,neg_mul,neg_mul,mean_coeff,slope]
  ring

theorem neg_area_first {A : Set S} (hA : MeasurableSet A) (e v : E) :
    deriv (areaCurve A (-column e v)) 0 = -slope A e v := by
  unfold areaCurve
  rw [(exponential_area_hasDeriv_zero volume _ A hA).deriv]
  change firstMomentVariation σ A d₀ _ - (σ).real A *
    firstMomentVariation σ univ d₀ _ = _
  rw [neg_first,neg_first,mean_coeff,slope]
  ring

theorem area_second {A : Set S} (hA : MeasurableSet A) (e v : E) :
    HasDerivAt (deriv (areaCurve A (column e v))) (bend A e v) 0 := by
  have h := (area_diff2 (column e v) hA).hasDerivAt
  rw [exponential_area_second_deriv_zero volume _ A hA (column_symm e v),
    show probability (volume : Measure E) = σ from rfl,
    show area (volume : Measure E) A = (σ).real A from rfl, raw_second,raw_second,
    raw_first,raw_first,neg_mul,neg_mul,mean_coeff] at h
  convert! h using 1
  unfold bend slope
  ring

theorem neg_area_second {A : Set S} (hA : MeasurableSet A) (e v : E) :
    HasDerivAt (deriv (areaCurve A (-column e v))) (bend A e v) 0 := by
  have h := (area_diff2 (-column e v) hA).hasDerivAt
  rw [exponential_area_second_deriv_zero volume _ A hA (neg_column_symm e v),
    show probability (volume : Measure E) = σ from rfl,
    show area (volume : Measure E) A = (σ).real A from rfl, neg_second,neg_second,
    neg_first,neg_first,mean_coeff] at h
  convert! h using 1
  unfold bend slope
  ring

def penalty (x y : S) (L : Op) (t : ℝ) := logFlow L x t + logFlow (-L) y t

theorem penalty_diff (x y : S) (L : Op) (t : ℝ) :
    DifferentiableAt ℝ (penalty x y L) t :=
  (logFlow_diff L x t).add (logFlow_diff (-L) y t)

theorem penalty_deriv (x y : S) (L : Op) :
    deriv (penalty x y L) = fun t => deriv (logFlow L x) t + deriv (logFlow (-L) y) t :=
  funext fun t => ((logFlow_diff L x t).hasDerivAt.add
    (logFlow_diff (-L) y t).hasDerivAt).deriv

theorem penalty_first (x y : S) (e : E) :
    deriv (penalty x y (column e e)) 0 = ‖H e x.val‖^2 - ‖H e y.val‖^2 := by
  simp only [penalty_deriv,logFlow_first,neg_apply,inner_neg_right,diagonal_eval,sub_eq_add_neg]

theorem penalty_second (x y : S) (e v : E) :
    HasDerivAt (deriv (penalty x y (column e v))) (logBend x e v + logBend y e v) 0 := by
  rw [penalty_deriv]
  have h := (logFlow_second (column e v) x (column_symm e v)).add
    (logFlow_second (-column e v) y (neg_column_symm e v))
  simp only [neg_apply,norm_neg,inner_neg_right,neg_sq] at h
  exact h

end FiniteBorsuk.RankCap
