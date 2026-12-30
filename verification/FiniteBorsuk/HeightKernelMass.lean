import FiniteBorsuk.HeightQuadratic
import FiniteBorsuk.HeightIncidenceBound
import FiniteBorsuk.HeightBlocks

/-! Integrate a finite operator estimate against perpendicular
incidence. Retain the actual joint mass in the result. -/
noncomputable section
open Configuration PointCount Scales MeasureTheory Set Metric Filter
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def rawKernel (A B S T : Finset Vector9) (L : ℕ) (K : Vector9 → Vector9 → ℂ) :=
  ∑ a ∈ S, ∑ b ∈ T, K a b * (contact A B L a b : ℂ)

def rawMass (A B S T : Finset Vector9) (L : ℕ) :=
  ∑ a ∈ S, ∑ b ∈ T, contact A B L a b

def values (A : Finset Vector9) (L : ℕ) (z : Space) (a : Vector9) := occupancy A L a z

def joint (A B S T : Finset Vector9) (L : ℕ) (z : Space × Space) :=
  (∑ a ∈ S, values A L z.1 a) * ∑ b ∈ T, values B L z.2 b

def signal (A B S T : Finset Vector9) (L : ℕ) (K : Vector9 → Vector9 → ℂ)
    (z : Space × Space) := cross S T K (values A L z.1) (values B L z.2)

variable {L i : ℕ} {x y : Space} (A B S T : Finset Vector9) (K : Vector9 → Vector9 → ℂ)

theorem joint_integral (hL : 0 < L) : Integrable (joint A B S T L) incidence ∧
    (∫ z, joint A B S T L z ∂incidence) = rawMass A B S T L := by
  have h (a b : Vector9) : Integrable (fun z => values A L z.1 a * values B L z.2 b) incidence :=
    pair_integrable (field_measurable _ _ _ _) (field_measurable _ _ _ _)
      (occupancy_range hL A a) (occupancy_range hL B b)
  have hi (a : Vector9) := integrable_finsetSum T (fun b _ => h a b)
  have eq : joint A B S T L = fun z => ∑ a ∈ S, ∑ b ∈ T, values A L z.1 a * values B L z.2 b := by
    funext z
    rw [joint,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [eq,integral_finsetSum _ (fun a _ => hi a)]
  refine ⟨integrable_finsetSum _ (fun a _ => hi a),Finset.sum_congr rfl fun a _ => ?_⟩
  rw [integral_finsetSum _ (fun b _ => h a b)]
  rfl

theorem signal_integral (hL : 0 < L) : Integrable (signal A B S T L K) incidence ∧
    (∫ z, signal A B S T L K z ∂incidence) = rawKernel A B S T L K := by
  have h (a b : Vector9) : Integrable (fun z => values A L z.1 a * values B L z.2 b) incidence :=
    pair_integrable (field_measurable _ _ _ _) (field_measurable _ _ _ _)
      (occupancy_range hL A a) (occupancy_range hL B b)
  have hw (a b : Vector9) : Integrable
      (fun z => K a b * ((values A L z.1 a * values B L z.2 b : ℝ) : ℂ)) incidence :=
    (h a b).ofReal.const_mul (K a b)
  have hi (a : Vector9) := integrable_finsetSum T (fun b _ => hw a b)
  unfold signal cross
  refine ⟨integrable_finsetSum S (fun a _ => hi a),?_⟩
  refine (integral_finsetSum S (fun a _ => hi a)).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (integral_finsetSum T (fun b _ => hw a b)).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul,integral_complex_ofReal]
  rfl

theorem joint_nonneg (hL : 0 < L) (z : Space × Space) : 0 ≤ joint A B S T L z :=
  mul_nonneg (Finset.sum_nonneg fun a _ => (occupancy_range hL A a z.1).1)
    (Finset.sum_nonneg fun b _ => (occupancy_range hL B b z.2).1)

def Supported (A : Finset Vector9) (L i : ℕ) (x : Space) :=
  ∀ a z, z ∉ ball x (1.02*s i) → values A L z a = 0

theorem near_supported {C : List Vector9} (hi : i < 16) (hL : 0 < L)
    (hl : L ≤ SieveData.M*T₄₄) (t : Tags (SieveData.J^i)) (x : Space) :
    Supported (nearby C i t x).toFinset L i x := by
  intro a z hz
  apply Complex.ofReal_eq_zero.mp
  apply (occupancy_ball hi hL hl C t x a).zero
  rw [mem_closedBall,HeightArc.Smooth.radius]
  rw [mem_ball] at hz
  linarith [s_pos i]

theorem supported_zero (ha : Supported A L i x) (hb : Supported B L i y)
    {z : Space × Space} (hz : z ∉ window x y i) :
    signal A B S T L K z = 0 := by
  by_cases h : z.1 ∈ ball x (1.02*s i)
  · have g : z.2 ∉ ball y (1.02*s i) := fun hv => hz ⟨h,hv⟩
    simp only [signal,cross,fun b => hb b z.2 g,mul_zero,Complex.ofReal_zero,Finset.sum_const_zero]
  simp only [signal,cross,fun a => ha a z.1 h,zero_mul,Complex.ofReal_zero,mul_zero,
    Finset.sum_const_zero]

theorem kernel_mass (hL : 0 < L) (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (ha : Supported A L i x) (hb : Supported B L i y) {d c : ℝ} (hd : 0 ≤ d)
    (bound : ∀ z, d * ‖signal A B S T L K z‖^2 ≤ c^2 * joint A B S T L z) :
    d * ‖rawKernel A B S T L K‖^2 ≤ 80*(s i:ℝ)^17 * (c^2 * rawMass A B S T L) := by
  let U := window x y i
  let u := U.indicator (fun _ => (1:ℝ))
  have un (z) : 0 ≤ u z := indicator_nonneg (fun _ _ => zero_le_one) _
  have ui : Integrable u incidence :=
    (integrable_const _).indicator (window_measurable _ _ _)
  have ue : (∫ z, u z ∂incidence) ≤ 80*(s i:ℝ)^17 := by
    unfold u U
    rw [integral_indicator (window_measurable _ _ _),
      setIntegral_const,smul_eq_mul,mul_one]
    exact window_mass hx hy
  obtain ⟨fi,fe⟩ := signal_integral A B S T K hL
  obtain ⟨ji,je⟩ := joint_integral A B S T hL
  have vn (z) := mul_nonneg (sq_nonneg c) (joint_nonneg A B S T hL z)
  have q (z) : ‖(Real.sqrt d:ℂ)*signal A B S T L K z‖^2 ≤
      u z * (c^2 * joint A B S T L z) := by
    by_cases h : z ∈ U
    · rw [show u z = 1 from indicator_of_mem h _,one_mul,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,Real.sq_sqrt hd]
      exact bound z
    rw [supported_zero A B S T K ha hb h,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (un z) (vn z)
  have h := square_integral (fi.const_mul (Real.sqrt d:ℂ)) ui (ji.const_mul (c^2))
    un vn q (mul_pos (by norm_num) (pow_pos (s_pos i) 17)) ue
  rw [integral_const_mul,integral_const_mul,fe,je,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hd] at h
  exact h

end FiniteBorsuk.Height
