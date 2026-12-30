import FiniteBorsuk.HeightCenteredReflect

/-!
# Replacing one pair of atoms by its product of centered cubes

Reflect one variable at a time. No mixed term needs to be estimated
by an absolute first moment.
-/

noncomputable section
open MeasureTheory Set Configuration
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth

def rect (L : ℕ) (N : ℝ) (x y : Vector9) :=
  centerCube L N x ×ˢ centerCube L N y

def phase (t : ℝ) (p : Space × Space) := osc (t * ⟪p.1,p.2⟫)

def atom (L : ℕ) (N : ℝ) (x y : Vector9) (t : ℝ) :=
  ∫ p in rect L N x y, phase t p

variable {L : ℕ} {N : ℝ} {x y : Vector9}

theorem rect_measurable : MeasurableSet (rect L N x y) :=
  (center_measurable _ _ _).prod (center_measurable _ _ _)

theorem rect_finite : volume (rect L N x y) ≠ ⊤ := by
  rw [rect,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top (cube_finite _ _) (cube_finite _ _)

theorem phase_integrable (t : ℝ) : IntegrableOn (phase t) (rect L N x y) := by
  letI : IsFiniteMeasure (volume.restrict (rect L N x y)) := isFiniteMeasure_restrict.mpr rect_finite
  exact Integrable.of_bound (by unfold phase osc; fun_prop) 1
    (Filter.Eventually.of_forall fun p => (osc_unit _).le)

theorem continuous_atom (L : ℕ) (N : ℝ) (x y : Vector9) :
    Continuous (atom L N x y) := by
  letI : IsFiniteMeasure (volume.restrict (rect L N x y)) := isFiniteMeasure_restrict.mpr rect_finite
  unfold atom
  exact continuous_of_dominated (F:=phase) (bound := fun _ => (1:ℝ))
    (fun t => (phase_integrable t).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun p => (osc_unit _).le)
    (integrable_const _)
    (Filter.Eventually.of_forall fun p => by unfold phase osc; fun_prop)

theorem two_cubes (hn : 0 < N) (hx : ‖position N x‖ ≤ 1)
    (hy : ∀ w ∈ centerCube L N y, ‖w‖ ≤ 1) (t : ℝ) :
    ‖atom L N x y t - ((((L:ℝ)/N)^9:ℝ):ℂ)^2 *
        osc (t * ⟪position N x,position N y⟫)‖ ≤
      144*((L:ℝ)/N*t)^2 * (((L:ℝ)/N)^9)^2 := by
  let D := centerCube L N x
  let E := centerCube L N y
  let V := ((L:ℝ)/N)^9
  have hv : 0 ≤ V := by unfold V; positivity
  let F (z w : Space) := osc (t*⟪z,w⟫)
  let G (w : Space) := F (position N x) w
  have hrect : volume.restrict (rect L N x y) =
      (volume.restrict D).prod (volume.restrict E) := (Measure.prod_restrict _ _).symm
  have hi : Integrable (Function.uncurry F) ((volume.restrict D).prod (volume.restrict E)) := by
    rw [← hrect]
    exact phase_integrable (x:=x) (y:=y) (L:=L) (N:=N) t
  have eq : atom L N x y t = ∫ w in E, ∫ z in D, F z w := by
    rw [atom,hrect]
    exact integral_prod_symm _ hi
  have left :
      ‖atom L N x y t - (V:ℂ) * ∫ w in E, G w‖ ≤
        72*((L:ℝ)/N*t)^2 * V^2 := by
    letI : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr (cube_finite _ _)
    have hG : IntegrableOn G E := Integrable.of_bound
      (by unfold G F osc; fun_prop) 1 (Filter.Eventually.of_forall fun w => (osc_unit _).le)
    have hI : Integrable (fun w => ∫ z in D, F z w) (volume.restrict E) :=
      hi.integral_prod_right
    rw [eq,← integral_const_mul,← integral_sub hI (hG.const_mul (V:ℂ))]
    refine (norm_setIntegral_le_of_norm_le_const (s:=E) (C:=72*((L:ℝ)/N*t)^2*V)
      (lt_top_iff_ne_top.mpr (cube_finite _ _)) (fun w hw => one_cube L hn x (hy w hw) t)).trans_eq ?_
    rw [show volume.real E = V from center_volume _ hn _,sq V,mul_assoc _ V V]
  have right : ‖(V:ℂ) * (∫ w in E, G w) - (V:ℂ)^2 * G (position N y)‖ ≤
      72*((L:ℝ)/N*t)^2 * V^2 := by
    have h : ‖(∫ w in E, G w) - (V:ℂ) * G (position N y)‖ ≤
        72*((L:ℝ)/N*t)^2 * V := by
      simp only [G,F,real_inner_comm _ (position N x)]
      exact one_cube L hn y hx t
    rw [sq,mul_assoc,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv]
    exact (mul_le_mul_of_nonneg_left h hv).trans_eq (by ring)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((V:ℂ) * ∫ w in E, G w) _).trans
    ((add_le_add left right).trans_eq ?_)
  unfold V
  ring

private theorem first_difference (a b : ℝ) : ‖osc a - osc b‖ ≤ 8 * |a-b| := by
  have he : osc a = osc b * Complex.exp (Complex.I * ((2*Real.pi*(a-b):ℝ):ℂ)) := by
    unfold osc
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [he,← mul_sub_one,norm_mul,osc_unit,one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(a-b))).trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

/-- A second estimate with linear dependence on the thickness,
convenient for comparisons between arbitrary moduli. -/
theorem linear_cubes (hn : 0 < N) (hx : ‖position N x‖ ≤ 1)
    (hy : ∀ w ∈ centerCube L N y, ‖w‖ ≤ 1) (t : ℝ) :
    ‖atom L N x y t - ((((L:ℝ)/N)^9:ℝ):ℂ)^2 *
        osc (t * ⟪position N x,position N y⟫)‖ ≤
      24*((L:ℝ)/N)*|t| * (((L:ℝ)/N)^9)^2 := by
  let D := rect L N x y
  have hd : volume D ≠ ⊤ := rect_finite
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hd
  have hv : volume.real D = (((L:ℝ)/N)^9)^2 := by
    rw [Measure.real,show D = centerCube L N x ×ˢ centerCube L N y from rfl,
      Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
    exact (congrArg₂ (· * ·) (center_volume L hn x) (center_volume L hn y)).trans (sq _).symm
  let c := osc (t*⟪position N x,position N y⟫)
  have eq : (∫ _ in D, c) = ((((L:ℝ)/N)^9:ℝ):ℂ)^2 * c := by
    rw [setIntegral_const,Complex.real_smul,hv,Complex.ofReal_pow]
  change ‖(∫ p in D, phase t p) - _ * c‖ ≤ _
  rw [← eq, ← integral_sub (phase_integrable t) (integrable_const _), ← hv]
  apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hd)
  intro p hp
  have h₁ := (abs_real_inner_le_norm (p.1-position N x) p.2).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hy p.2 hp.2))
  have h₂ := (abs_real_inner_le_norm (position N x) (p.2-position N y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hx)
  rw [inner_sub_left, ← dist_eq_norm] at h₁
  rw [inner_sub_right, ← dist_eq_norm] at h₂
  have h₃ : |⟪p.1,p.2⟫ - ⟪position N x,position N y⟫| ≤ 3*((L:ℝ)/N) := by
    rw [abs_le]
    obtain ⟨a,b⟩ := abs_le.mp (h₁.trans (center_distance L hn hp.1))
    obtain ⟨a',b'⟩ := abs_le.mp (h₂.trans (center_distance L hn hp.2))
    constructor <;> linarith
  unfold phase c
  refine (first_difference _ _).trans ?_
  rw [← mul_sub,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left h₃ (abs_nonneg t)]

end FiniteBorsuk.Height.Centered
