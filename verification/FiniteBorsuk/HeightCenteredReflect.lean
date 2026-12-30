import FiniteBorsuk.HeightCentered
import FiniteBorsuk.HeightArcSlices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A centered cube has a quadratic phase error

Pair each point with its reflection. Half-open cubes agree almost
everywhere with the corresponding closed cubes. The two phases together
give a square of a first difference of the exponential, avoiding any
condition on the size of the frequency.
-/

noncomputable section
open MeasureTheory Set Configuration
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth

private theorem reflect_integral (L : ℕ) (N : ℝ) (v : Vector9) (f : Space → ℂ) :
    (∫ z in centerCube L N v, f (position N v + position N v - z)) =
    ∫ z in centerCube L N v, f z := by
  let a : Corner := fun i => (v i : ℝ)/N - L/N/2
  let b : Corner := fun i => a i + L/N
  let D : Set Space := WithLp.ofLp ⁻¹' Icc a b
  have hD : MeasurableSet D := (PiLp.volume_preserving_ofLp (Fin 9)).measurable
    measurableSet_Icc
  have h : centerCube L N v =ᵐ[volume] D := by
    have h' : (univ.pi fun i => Ico (a i) (b i)) =ᵐ[volume] Icc a b :=
      Measure.univ_pi_Ico_ae_eq_Icc
    exact (PiLp.volume_preserving_ofLp (Fin 9)).quasiMeasurePreserving.ae h'
  let c := position N v + position N v
  have sym (z : Space) (hz : z ∈ D) : c-z ∈ D := by
    change a ≤ WithLp.ofLp z ∧ WithLp.ofLp z ≤ b at hz
    change a ≤ WithLp.ofLp (c-z) ∧ WithLp.ofLp (c-z) ≤ b
    constructor
    · intro i
      change (v i:ℝ)/N - L/N/2 ≤ (v i:ℝ)/N + (v i:ℝ)/N - z i
      have hh : z i ≤ (v i:ℝ)/N - L/N/2 + L/N := hz.2 i
      linarith
    · intro i
      change (v i:ℝ)/N + (v i:ℝ)/N - z i ≤ (v i:ℝ)/N - L/N/2 + L/N
      have hh : (v i:ℝ)/N - L/N/2 ≤ z i := hz.1 i
      linarith
  rw [setIntegral_congr_set h,setIntegral_congr_set h,← integral_indicator hD,
    ← integral_indicator hD,← integral_sub_left_eq_self (D.indicator f) volume c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,indicator_of_mem (sym z hz)]
  · have hn : c-z ∉ D := fun h' => hz (by simpa using sym (c-z) h')
    rw [indicator_of_notMem hz,indicator_of_notMem hn]

private theorem osc_add (a b : ℝ) : osc (a+b) = osc a * osc b := by
  rw [osc,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

private theorem osc_diff (v : ℝ) : ‖osc v - 1‖ ≤ 8 * |v| := by
  have he : osc v = Complex.exp (Complex.I * ((2*Real.pi*v:ℝ):ℂ)) := by
    unfold osc
    push_cast
    ring_nf
  rw [he]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*v)).trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

private theorem pair_bound (a u : ℝ) :
    ‖osc a + osc (2*u-a) - 2 * osc u‖ ≤ 64 * (a-u)^2 := by
  have ha := osc_add (2*u-a) (a-u)
  have hb := osc_add u (a-u)
  rw [show 2*u-a+(a-u) = u by ring] at ha
  rw [show u+(a-u) = a by ring] at hb
  have eq : osc a + osc (2*u-a) - 2 * osc u = osc (2*u-a) * (osc (a-u) - 1)^2 := by
    rw [hb,ha]
    ring
  rw [eq,norm_mul,norm_pow,osc_unit,one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (osc_diff _) 2).trans_eq (by rw [mul_pow,sq_abs]; norm_num)

theorem one_cube (L : ℕ) {N : ℝ} (hn : 0 < N) (v : Vector9)
    {w : Space} (hw : ‖w‖ ≤ 1) (t : ℝ) :
    ‖(∫ z in centerCube L N v, osc (t*⟪z,w⟫)) -
      ((((L:ℝ)/N)^9:ℝ):ℂ) * osc (t*⟪position N v,w⟫)‖ ≤
      72 * ((L:ℝ)/N*t)^2 * ((L:ℝ)/N)^9 := by
  let F (z : Space) := osc (t * ⟪z,w⟫)
  let p := position N v
  let D := centerCube L N v
  have hD : volume D ≠ ⊤ := cube_finite _ _
  have h := reflect_integral L N v F
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD
  have hi : IntegrableOn F D :=
    Integrable.of_bound (by unfold F osc; fun_prop) 1
      (Filter.Eventually.of_forall fun z => (osc_unit _).le)
  have hi' : IntegrableOn (fun z => F (p+p-z)) D :=
    Integrable.of_bound (by unfold F osc; fun_prop) 1
      (Filter.Eventually.of_forall fun z => (osc_unit _).le)
  let G := fun z => F z + F (p+p-z) - 2 * F p
  have bound : ‖∫ z in D, G z‖ ≤ 144*((L:ℝ)/N*t)^2 * volume.real D := by
    apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hD)
    intro z hz
    have he : t*⟪p+p-z,w⟫ = 2*(t*⟪p,w⟫) - t*⟪z,w⟫ := by
      rw [inner_sub_left,inner_add_left]
      ring
    have hb : |⟪z-p,w⟫| ≤ 3*((L:ℝ)/N/2) :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
        (by rw [← dist_eq_norm]; exact center_distance _ hn hz))
    unfold G F
    rw [he]
    refine (pair_bound _ _).trans ?_
    rw [← mul_sub,← inner_sub_left,mul_pow]
    have sq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at sq
    linarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg t)]
  change ‖(∫ z in D, F z) - _ * F p‖ ≤ _
  change (∫ z in D, F (p+p-z)) = ∫ z in D, F z at h
  unfold G at bound
  have ha : Integrable (fun z => F z + F (p+p-z)) (volume.restrict D) := hi.add hi'
  rw [integral_sub ha (integrable_const _),integral_add hi hi',h,setIntegral_const,
    Complex.real_smul,show volume.real D = ((L:ℝ)/N)^9 from center_volume L hn v] at bound
  have he : ∀ a b c : ℂ, a + a - b * (2*c) = 2*(a - b*c) := by intros; ring
  rw [he,norm_mul,Complex.norm_ofNat] at bound
  linarith only [bound]

end FiniteBorsuk.Height.Centered
