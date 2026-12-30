import FiniteBorsuk.RankCapLaplace
import FiniteBorsuk.RankCapKernel

/-!
# Rigidity at the single-family cap bound

A nonisotropic first moment gives the cap by the sharp rearrangement
inequality. Isotropy would imply agreement of all moments, contradicted
by the powers of the kernel 2(1-|e*x|²) on compact independent sets.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.RankCap
open Series

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "m₀" => (Module.finrank ℝ K : ℝ)

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [Fact (3 ≤ n)] in
private theorem polynomial (A : Set S) (h : ∀ m, ∀ e : E, P A m e = 0)
    (e : S) (j : ℕ) : (∫ x in A, (1-zed e.val x)^j ∂σ) =
      (σ).real A * ∫ x, (1-zed e.val x)^j ∂σ := by
  have he (x : S) : (1-zed e.val x)^j =
      ∑ i ∈ Finset.range (j+1), ((-1:ℝ)^i * (j.choose i:ℝ)) * zed e.val x^i := by
    rw [sub_eq_neg_add,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow,one_pow]; ring
  have hi (i : ℕ) : Integrable
      (fun x : S => ((-1:ℝ)^i * (j.choose i:ℝ)) * zed e.val x^i) σ :=
    (continuous_const.mul ((zed_cont e.val).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn),
    integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq := sub_eq_zero.mp (h i e.val)
  rw [integral_const_mul,integral_const_mul,heq]; ring

theorem isotropic_impossible {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (hα : (σ).real A = (β₀).B (1/2))
    (h₁ : ∀ e : E, P A 1 e = 0) : False := by
  let f (e x : S) := 1-zed e.val x
  refine kernel_conflict hA (hα.symm ▸ (β₀).half_int.1) f
    (continuous_const.sub continuous_zed)
    (fun x y => sub_nonneg.mpr ((le_abs_self _).trans (zed_le x y)))
    (fun x y => by unfold f; rw [zed_symm]) ?_ ?_ ?_
  · intro x hx y hy
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (hi x hx y hy))
    unfold f zed
    rw [mem_sphere_zero_iff_norm.mp x.property]
    linarith
  · let y := axis K (0:Fin n)
    obtain ⟨x,hx⟩ := perp_exists y
    exact ⟨x,y,by simp [f,zed,hx,mem_sphere_zero_iff_norm.mp x.property]; norm_num⟩
  · intro j
    let g (r : ℝ) := (1-(2*r-1))^j
    let I := ∫ r in (0:ℝ)..1, g r * (β₀).f r
    have h (x : S) : (∫ y, f x y ^ j ∂σ) = I := by
      unfold f zed
      rw [mem_sphere_zero_iff_norm.mp x.property,one_pow]
      exact beta_law x g (by unfold g; fun_prop)
    exact ⟨I,h,fun x => (polynomial A (all_P hA hi hα h₁) x j).trans (by rw [← h x])⟩

theorem P_one (A : Set S) (e : S) :
    d₀ * P A 1 e.val = 2*(d₀ * ⟪e.val,moment A e.val⟫ - m₀ * (σ).real A) := by
  have hi : Integrable (fun x : S => 2 * ‖H e.val x.val‖^2) σ :=
    (continuous_const.mul (continuous_proj_sq _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf := full_moment e.val
  rw [mem_sphere_zero_iff_norm.mp e.property,one_pow,mul_one] at hf
  simp only [P,gap,pow_one,zed,mem_sphere_zero_iff_norm.mp e.property,one_pow]
  rw [integral_sub hi.integrableOn (integrable_const _), integral_sub hi (integrable_const _),
    setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,
    integral_const_mul,integral_const_mul,moment_self]
  linear_combination -2*(σ).real A*hf

theorem max_pos {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (hα : (σ).real A = (β₀).B (1/2))
    (e : S) (he : ∀ x : S, ⟪x.val,moment A x.val⟫ ≤ ⟪e.val,moment A e.val⟫) :
    0 < d₀ * ⟪e.val,moment A e.val⟫ - m₀ * (σ).real A := by
  by_contra! h
  have hd : 0 < d₀ := by rw [← params_N K n]; exact (β₀).N_pos
  have hle (x : S) : P A 1 x.val ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hd
    rw [P_one]; linarith [mul_le_mul_of_nonneg_left (he x) hd.le]
  apply isotropic_impossible hA hi hα
  intro v
  obtain ⟨u,hu⟩ := normalized_exists v
  rw [hu,P_smul,avg_zero (continuous_P A 1) hle (avg_P A 1) u,mul_zero]

private theorem Beta.lower (p : Beta) {g : ℝ} (h : 0 < g)
    (hc : deriv (deriv (p.H 0)) (p.B (1/2)) * g^2 +
      2*(p.k:ℝ) * deriv (p.H 0) (p.B (1/2)) * g ≤ 0) : p.gamma (1/2) ≤ g := by
  have hh := p.ratio_h p.half_int
  rw [p.deriv_half,div_one,p.invB_B (by norm_num)] at hh
  have he : p.H 0 = p.h := by ext x; simp [Beta.H]
  rw [he,p.deriv_half,hh] at hc
  have hp := p.gamma_pos (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by norm_num)
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast p.k_pos
  have hs := mul_nonpos_of_nonneg_of_nonpos hp.le hc
  have ht : p.gamma (1/2) * (-(2*(p.k:ℝ))/p.gamma (1/2)*g^2 + 2*(p.k:ℝ)*1*g) =
      (2*(p.k:ℝ)*g)*(p.gamma (1/2)-g) := by field_simp; ring
  rw [ht] at hs
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs (by positivity))

theorem rigid_pointwise {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (hα : (σ).real A = (β₀).B (1/2)) :
    ∃ e : S, A =ᵐ[σ] {x : S | 1/2 < ‖H e.val x.val‖^2} := by
  obtain ⟨e,hev,_,he⟩ := max_moment A
  have hp := max_pos hA hi hα e he
  have h := critical_inequality hA hA (hα.symm ▸ (β₀).half_int)
    (critical_self hA hi hα e) e hev
  dsimp only at h
  rw [zero_mul,add_zero] at h
  have hl := (β₀).lower hp (by rw [←hα]; exact h)
  have hu := upper_moment A hA e (by norm_num) hα
  dsimp only at hu
  rw [← moment_self] at hu
  exact ⟨e,hu.2 (le_antisymm hu.1 hl)⟩

/-- The single-family conclusion of the rank-one cap theorem, on the
sphere of representatives. Both complex and quaternionic scalars
are instances. Incidence zero includes pointwise independence. -/
theorem single (a b : S) (hab : H a.val b.val = 0) (A : Set S) (hA : MeasurableSet A)
    (hz : incidence a b (A ×ˢ A) = 0) :
    (σ).real A ≤ (β₀).B (1/2) ∧
    ((σ).real A = (β₀).B (1/2) →
      ∃ e : S, A =ᵐ[σ] {x : S | 1/2 < ‖H e.val x.val‖^2}) := by
  refine ⟨single_bound a b hab A hA hz, ?_⟩
  intro he
  obtain ⟨N,hN,hn,hi⟩ := representatives a b hab A A hA hA hz
  have hr : (σ).real N = 0 := by simp [measureReal_def,hn]
  obtain ⟨e,hc⟩ := rigid_pointwise (hA.diff hN)
    (fun x hx y hy => hi _ hx.1 hx.2 _ hy.1 hy.2)
    (by rw [measureReal_sdiff_null hr,he])
  refine ⟨e,EventuallyEq.trans ?_ hc⟩
  have hzN : ∀ᵐ x ∂σ, x ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using! hn
  filter_upwards [hzN] with x hx
  apply propext
  exact ⟨fun h => ⟨h,hx⟩, fun h => h.1⟩

end FiniteBorsuk.RankCap
