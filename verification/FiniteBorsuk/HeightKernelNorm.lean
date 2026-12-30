import FiniteBorsuk.HeightKernelMass

/-!
Divide the integrated bound by the exact number of permitted sites.
The same estimate applies to two distinct child classes.
-/
noncomputable section
open Configuration PointCount SieveData Scales MeasureTheory Set
open scoped Classical
namespace FiniteBorsuk.Height

def averagedKernel (A B : Finset Vector9) (L j : ℕ) (t w : Tags (J^j))
    (K : Vector9 → Vector9 → ℂ) : ℂ :=
  rawKernel A B (sites L j t) (sites L j w) L K /
    (((sites L j t).card:ℂ)*(sites L j w).card)

private theorem divide_bound (d c : ℝ) (a : ℂ) (b : ℝ) (n : ℕ)
    (h : d * ‖a‖^2 ≤ c * ((n:ℝ)^2 * b)) :
    d * ‖a / ((n:ℂ)*n)‖^2 ≤ c * (b / ((n:ℝ)*n)) := by
  rw [norm_div,norm_mul,Complex.norm_natCast,div_pow,← mul_div_assoc,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  by_cases hn : n = 0
  · simp [hn]
  field_simp

variable {i j L : ℕ} {x y : Space} {A B : Finset Vector9}

theorem mean_kernel_sq (hL : 0 < L) (dv : M ∣ L) (hj : j ≤ 16)
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (ha : Supported A L i x)
    (hb : Supported B L i y) {d : ℝ} (hd : 0 ≤ d) (t w : Tags (J^j))
    (K : Vector9 → Vector9 → ℂ) (hK : ∀ f g : Vector9 → ℝ,
      (∀ u, f u ∈ Icc (0:ℝ) 1) → (∀ v, g v ∈ Icc (0:ℝ) 1) →
      d * ‖cross (sites L j t) (sites L j w) K f g‖^2 ≤
      ((sites L j t).card:ℝ)^2 * (∑ u ∈ sites L j t, f u) * ∑ v ∈ sites L j w, g v) :
    d * ‖averagedKernel A B L j t w K‖^2 ≤
      80*(s i:ℝ)^17 * pairMass incidence (siteField A L j t) (siteField B L j w) := by
  have h := kernel_mass A B (sites L j t) (sites L j w) K hL hx hy ha hb
    (c := (sites L j t).card) hd (fun z =>
      (hK (values A L z.1) (values B L z.2)
        (fun u => occupancy_range hL A u z.1) (fun v => occupancy_range hL B v z.2)).trans_eq
        (mul_assoc _ _ _))
  rw [averagedKernel,pair_sum A B hL,sites_same hj hL dv w t]
  exact divide_bound _ _ _ _ _ h

theorem joint_mass_le (hL : 0 < L) (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (ha : Supported A L i x) (hb : Supported B L i y) (t w : Tags (J^j)) :
    pairMass incidence (siteField A L j t) (siteField B L j w) ≤ 80*(s i:ℝ)^17 := by
  let U := window x y i
  have ht : (∫ z, U.indicator (fun _ => (1:ℝ)) z ∂incidence) ≤ 80*(s i:ℝ)^17 := by
    rw [integral_indicator (window_measurable x y i),setIntegral_const,smul_eq_mul,mul_one]
    exact window_mass hx hy
  refine le_trans (integral_mono (pair_integrable (site_measurable _ _ _ _) (site_measurable _ _ _ _)
    (site_range hL A j t) (site_range hL B j w))
    ((integrable_const _).indicator (window_measurable x y i)) ?_) ht
  intro z
  by_cases e : z ∈ U
  · rw [indicator_of_mem e]
    exact mul_le_one₀ (site_range hL A j t z.1).2
      (site_range hL B j w z.2).1 (site_range hL B j w z.2).2
  rw [indicator_of_notMem e]
  change siteField A L j t z.1 * siteField B L j w z.2 ≤ 0
  by_cases a : z.1 ∈ Metric.ball x (1.02*s i)
  · have b : z.2 ∉ Metric.ball y (1.02*s i) := fun h => e ⟨a,h⟩
    have z0 : siteField B L j w z.2 = 0 := by
      simp only [siteField,show ∀ p, occupancy B L p z.2 = 0 from fun p => hb p _ b,
        Finset.sum_const_zero,zero_div]
    rw [z0,mul_zero]
  have z0 : siteField A L j t z.1 = 0 := by
    simp only [siteField,show ∀ p, occupancy A L p z.1 = 0 from fun p => ha p _ a,
      Finset.sum_const_zero,zero_div]
  rw [z0,zero_mul]

end FiniteBorsuk.Height
