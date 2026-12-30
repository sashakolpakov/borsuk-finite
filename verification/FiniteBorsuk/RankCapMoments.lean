import FiniteBorsuk.RankCapRadial

/-!
# Centered radial moments

Their averages over the axis vanish. The axial second-family inequality
then forces a polynomial identity between successive moments when the
first possible nonzero degree is odd.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.RankCap
open Series

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n
local notation "q₀" => Beta.order β₀

instance angular_pos : (σ).IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

def P (A : Set S) (j : ℕ) (e : E) := gap σ A j (zed e)

theorem zed_symm (e x : S) : zed e.val x = zed x.val e := by
  rw [zed,zed,mem_sphere_zero_iff_norm.mp e.property,mem_sphere_zero_iff_norm.mp x.property,
    ← H_star e.val,norm_star]

theorem continuous_zed : Continuous (fun p : S × S => zed p.1.val p.2) := by
  have hc : Continuous (fun p : S × S => H p.1.val p.2.val) :=
    continuous_pair.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact (continuous_const.mul (hc.norm.pow _)).sub
    ((continuous_subtype_val.comp continuous_fst).norm.pow _)

theorem integral_zed (e : S) : coeff q₀ 1 * (∫ x, zed e.val x ∂σ) = -((β₀).k : ℝ) := by
  have hf := full_moment e.val
  rw [mem_sphere_zero_iff_norm.mp e.property,one_pow,mul_one,← params_N K n,← params_m K n] at hf
  have h : coeff q₀ 1 = (β₀).N / 2 := by simpa [coeff] using (β₀).order_eq
  have hi : Integrable (fun x : S => 2 * ‖H e.val x.val‖ ^ 2) σ :=
    (continuous_const.mul (continuous_proj_sq _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold zed
  rw [mem_sphere_zero_iff_norm.mp e.property,one_pow,integral_sub hi (integrable_const _),
    integral_const_mul, integral_const,probReal_univ,one_smul,h,Beta.k_eq]
  linarith

theorem continuous_zed_sum (μ : Measure S) [IsFiniteMeasure μ] (j : ℕ) :
    Continuous (fun e : S => ∫ x, zed e.val x ^ j ∂μ) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ:=μ)
    (f:=fun e : S => fun x => zed e.val x ^ j)
    isCompact_univ (continuous_zed.pow j).continuousOn (by simp)

theorem continuous_P (A : Set S) (j : ℕ) : Continuous (fun e : S => P A j e.val) :=
  (continuous_zed_sum ((σ).restrict A) j).sub
    (continuous_const.mul (continuous_zed_sum σ j))

theorem avg_P (A : Set S) (j : ℕ) : (∫ e : S, P A j e.val ∂σ) = 0 := by
  let c := ∫ r in (0:ℝ)..1, (2*r-1)^j * (β₀).f r
  have he (x : S) : (∫ e : S, zed x.val e ^ j ∂σ) = c := by
    unfold zed
    rw [mem_sphere_zero_iff_norm.mp x.property,one_pow]
    exact beta_law x (fun r => (2*r-1)^j) (by fun_prop)
  have hd (x : S) : (∫ e : S, zed e.val x ^ j ∂σ) = c := by
    simp_rw [fun e : S => zed_symm e x]; exact he x
  have hm : Integrable (fun p : S × S => zed p.1.val p.2 ^ j)
      ((σ).prod ((σ).restrict A)) :=
    (continuous_zed.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold P gap
  simp_rw [he]
  rw [integral_sub ((continuous_zed_sum _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _),
    integral_integral_swap (f:=fun e : S => fun x => zed e.val x ^ j) hm]
  simp [hd]

theorem avg_zero {f : S → ℝ} (hf : Continuous f) (hn : ∀ x, f x ≤ 0)
    (he : (∫ x, f x ∂σ) = 0) (x : S) : f x = 0 := by
  have hp : 0 ≤ fun x => -f x := fun x => neg_nonneg.mpr (hn x)
  have h : (fun x => -f x) =ᵐ[σ] 0 :=
    (integral_eq_zero_iff_of_nonneg hp
      (hf.neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      (by rw [integral_neg,he,neg_zero])
  have h' := (hf.neg.ae_eq_iff_eq (μ:=σ) continuous_zero).mp h
  exact neg_eq_zero.mp (congrFun h' x)

theorem P_smul (A : Set S) (j : ℕ) (r : ℝ) (v : E) :
    P A j (r • v) = (r^2)^j * P A j v := by
  have hz (x : S) : zed (r • v) x = r^2 * zed v x := by
    rw [zed,zed,hs_left,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  unfold P gap
  simp_rw [hz,mul_pow]
  rw [integral_const_mul,integral_const_mul]; ring

theorem normalized_exists (x : E) : ∃ e : S, x = ‖x‖ • e.val := by
  by_cases hx : x = 0
  · exact ⟨axis K 0,by simp [hx]⟩
  have hn := norm_ne_zero_iff.mpr hx
  exact ⟨⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn])⟩,(smul_inv_smul₀ hn x).symm⟩

theorem odd_law {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (hα : (σ).real A = (β₀).B (1/2))
    {j : ℕ} (hj : Odd j) (hP : ∀ i < j, ∀ e : E, P A i e = 0)
    (h₁ : ∀ e : E, P A 1 e = 0) (v : E) :
    coeff q₀ (j+1) * P A (j+1) v =
      -((β₀).k:ℝ) * coeff q₀ j * (‖v‖^2 * P A j v) := by
  let f (e : S) := coeff q₀ (j+1) * P A (j+1) e.val -
    (coeff q₀ j * P A j e.val) * (-((β₀).k:ℝ))
  have hf : Continuous f :=
    (continuous_const.mul (continuous_P _ _)).sub
      ((continuous_const.mul (continuous_P _ _)).mul continuous_const)
  have hle (e : S) : f e ≤ 0 := by
    have hd := imbalance_deriv σ (zed_cont _) (zed_le e) A q₀ j
    rw [integral_zed] at hd
    apply (β₀).odd_test hj hd
    · intro he
      rw [imbalance_zero,he,show gap σ A 1 (zed e.val) = 0 from h₁ _, mul_zero]
    · have ht := expansion σ (zed_cont _) (zed_le e) A q₀ j (fun i hi => hP i hi e.val)
      have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
      filter_upwards [ht,hn.eventually ht,Metric.ball_mem_nhds (0:ℝ)
        (by norm_num : (0:ℝ) < 1/2)] with t hp hm hb
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hb
      have h := axial_bound hA hi e hb
      rwa [hp,hm,hα] at h
  have hint : (∫ e, f e ∂σ) = 0 := by
    unfold f
    rw [integral_sub,integral_const_mul,integral_mul_const,integral_const_mul,avg_P,avg_P]
    · ring
    · exact (continuous_const.mul (continuous_P _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((continuous_const.mul (continuous_P _ _)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  obtain ⟨e,he⟩ := normalized_exists v
  have ht₀ := avg_zero hf hle hint e
  unfold f at ht₀
  have ht := sub_eq_zero.mp ht₀
  conv_lhs => rw [he,P_smul,pow_succ (‖v‖^2) j]
  conv_rhs => arg 2; arg 2; rw [he,P_smul]
  linear_combination ((‖v‖^2)^j * ‖v‖^2)*ht

end FiniteBorsuk.RankCap
