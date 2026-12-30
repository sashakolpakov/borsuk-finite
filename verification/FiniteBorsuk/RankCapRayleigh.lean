module

public import FiniteBorsuk.RankCapRankOne
public import FiniteBorsuk.RankCapFrame
public import FiniteBorsuk.RankCapSplit
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The extremal moment as a real Rayleigh quotient -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.RankCap

variable {K : Type} [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "m₀" => (Module.finrank ℝ K : ℝ)
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "Axis" => Fin (Module.finrank ℝ E)
local notation "σ" => angular K n


omit [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem arm_self (e x : E) : ⟪e,arm x x e⟫ = ‖H e x‖^2 := by
  rw [arm_apply,← hreal,H_turn,← H_star e,Scalars.cyclic,Scalars.sq,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one]

omit [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem diagonal_eval (e x : E) : ⟪x,column e e x⟫ = ‖H e x‖^2 := by
  rw [column_eval,arm_self]

omit [NormedStarGroup K] in
theorem integrable_arm (A : Set S) (e : E) :
    Integrable (fun x : S => arm x.val x.val e) ((σ).restrict A) := by
  have hc : Continuous (fun x : S => arm x.val x.val e) := by
    have he (x : S) : arm x.val x.val e =
        ∑ i, ⟪x.val,column e (onb i) x.val⟫ • onb i := by
      simp only [column_eval, (onb).sum_repr']
    simp_rw [he]
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def moment (A : Set S) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun e => ∫ x in A, arm x.val x.val e ∂σ
    map_add' := by
      intro e v
      simp_rw [map_add]
      exact integral_add (integrable_arm A e) (integrable_arm A v)
    map_smul' := by
      intro c e
      simp_rw [map_smul]
      rw [integral_smul]; rfl }

theorem moment_coeff (A : Set S) (e v : E) :
    ⟪v,moment A e⟫ = ∫ x in A, ⟪x.val,column e v x.val⟫ ∂σ := by
  simp_rw [column_eval]
  exact ((innerSL ℝ v).integral_comp_comm (integrable_arm A e)).symm

theorem moment_self (A : Set S) (e : E) :
    ⟪e,moment A e⟫ = ∫ x in A, ‖H e x.val‖^2 ∂σ := by
  simp only [moment_coeff,diagonal_eval]

theorem moment_sa (A : Set S) : IsSelfAdjoint (moment A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪moment A x,y⟫ = ⟪x,moment A y⟫
  rw [real_inner_comm, moment_coeff, moment_coeff, show column x y = column y x by
    unfold column; rw [add_comm]]

theorem moment_sum (A : Set S) :
    ∑ i, ⟪onb i,moment A (onb i)⟫ = m₀ * (σ).real A := by
  simp_rw [moment_self]
  rw [← integral_finsetSum]
  · have he (x : S) : ∑ i, ‖H (onb i) x.val‖^2 = m₀ := by
      rw [hnorm_sum,mem_sphere_zero_iff_norm.mp x.property]; norm_num
    simp_rw [he]
    simp [mul_comm]
  · intro i _
    simp_rw [← diagonal_eval]
    exact (show Continuous (fun x : S =>
      ⟪x.val,column (onb i) (onb i) x.val⟫) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

/-- The extremal moment has a real eigenvector with eigenvalue
at least its mean eigenvalue. -/
theorem max_moment (A : Set S) : ∃ e : S,
    moment A e.val = ⟪e.val,moment A e.val⟫ • e.val ∧
    0 ≤ d₀ * ⟪e.val,moment A e.val⟫ - m₀ * (σ).real A ∧
    ∀ x : S, ⟪x.val,moment A x.val⟫ ≤ ⟪e.val,moment A e.val⟫ := by
  let M := moment A
  have he (x : E) : M.reApplyInnerSelf x = ⟪x,M x⟫ := by
    change ⟪M x,x⟫ = ⟪x,M x⟫
    exact real_inner_comm x (M x)
  have hc : Continuous M.reApplyInnerSelf := by
    rw [show M.reApplyInnerSelf = fun x => ⟪x,M x⟫ from funext he]; fun_prop
  obtain ⟨e,he',hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨(axis K (0:Fin n)).val,(axis K (0:Fin n)).property⟩ hc.continuousOn
  have hn := mem_sphere_zero_iff_norm.mp he'
  refine ⟨⟨e,he'⟩,?_,?_,?_⟩
  · have hloc : IsLocalExtrOn M.reApplyInnerSelf (Metric.sphere 0 ‖e‖) e := by
      rw [hn]; exact Or.inr hm.isLocalMaxOn
    have hh := (moment_sa A).eq_smul_self_of_isLocalExtrOn hloc
    have hh' : M.rayleighQuotient e = ⟪e,M e⟫ := by
      rw [ContinuousLinearMap.rayleighQuotient,he,hn,one_pow,div_one]
    rw [show (moment A).rayleighQuotient e = _ from hh'] at hh
    exact hh
  · have hle : ∑ i, ⟪onb i,moment A (onb i)⟫ ≤ ∑ _ : Axis, ⟪e,M e⟫ := by
      apply Finset.sum_le_sum
      intro i _
      have h := hm (show onb i ∈ Metric.sphere (0 : E) 1 from
        mem_sphere_zero_iff_norm.mpr ((onb).orthonormal.1 i))
      change M.reApplyInnerSelf (onb i) ≤ M.reApplyInnerSelf e at h
      rw [he, he] at h
      exact h
    rw [moment_sum, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_fin] at hle
    exact sub_nonneg.mpr hle
  · intro x
    have h : M.reApplyInnerSelf x.val ≤ M.reApplyInnerSelf e := hm x.prop
    rw [he,he] at h
    exact h

end FiniteBorsuk.RankCap
