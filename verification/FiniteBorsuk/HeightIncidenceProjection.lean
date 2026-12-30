import FiniteBorsuk.HeightSlice
import FiniteBorsuk.HeightArcSlices
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Scalar projection of a nine-dimensional ball

An orthogonal change of variables for one fixed nonzero axis and
ordinary Fubini give the density. The formula is pointwise in the
axis, so it requires no measurable choice of rotations.
-/

noncomputable section
open MeasureTheory Set Metric WithLp
open scoped RealInnerProductSpace Classical
namespace FiniteBorsuk.Height.Incidence
open HeightArc.Smooth

abbrev Cross := EuclideanSpace ℝ (Fin 8)

def density (y : Space) (s : ℝ) (z : Space) (u : ℝ) :=
  omega8 * s^8 / ‖z‖ * profile ((⟪y,z⟫ - u)/(s*‖z‖))

theorem density_zero (y : Space) (s : ℝ) (z : Space) :
    density y s z 0 = slice y s z := by simp [density,slice,offset]

private def raw : Space ≃ᵐ ℝ × Cross :=
  (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 8 → ℝ))))

private theorem raw_volume : MeasurePreserving raw :=
  (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 8))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 9 => ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin 9))

private theorem raw_apply (w : Space) :
    raw w = (w 0,toLp 2 (fun i : Fin 8 => w i.succ)) := by
  change (w 0,toLp 2 (fun i : Fin 8 => w ((0:Fin 9).succAbove i))) = _
  simp

private theorem raw_dist (y w : Space) :
    dist y w ^ 2 = ((raw y).1 - (raw w).1)^2 + dist (raw y).2 (raw w).2 ^ 2 := by
  rw [raw_apply,raw_apply,dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp only [PiLp.sub_apply,PiLp.toLp_apply]

private theorem coordinates (z : Space) :
    ∃ P : Space ≃ᵐ ℝ × Cross, MeasurePreserving P ∧
      (∀ w, ⟪z,w⟫ = ‖z‖ * (P w).1) ∧
      ∀ y w, dist y w ^ 2 = ((P y).1 - (P w).1)^2 + dist (P y).2 (P w).2 ^ 2 := by
  let v : Space := EuclideanSpace.single 0 ‖z‖
  let U : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {z-v})ᗮ.reflection
  have hv : ‖z‖ = ‖v‖ := by simp [v]
  have he : U z = v := Submodule.reflection_sub hv
  refine ⟨U.toMeasurableEquiv.trans raw,raw_volume.comp U.measurePreserving,?_,?_⟩
  · intro w
    change ⟪z,w⟫ = ‖z‖ * (raw (U w)).1
    rw [← U.inner_map_map z w,he,raw_apply]
    simp [v,EuclideanSpace.inner_single_left,mul_comm]
  · intro y w
    exact (congrArg (· ^ (2:ℕ)) (U.isometry.dist_eq y w).symm).trans (raw_dist _ _)

private def width (s a q : ℝ) := s * Real.sqrt (max (1 - ((a-q)/s)^2) 0)

private theorem width_sq {s : ℝ} (hs : 0 < s) (a q : ℝ) :
    width s a q ^ 2 = max (s^2 - (a-q)^2) 0 := by
  rw [width,mul_pow,Real.sq_sqrt (le_max_right _ _),
    mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  congr 1
  field_simp
  <;> ring

private theorem width_volume {s : ℝ} (hs : 0 < s) (a q : ℝ) (v : Cross) :
    volume.real (ball v (width s a q)) = omega8 * s^8 * profile ((a-q)/s) := by
  have hp : 0 ≤ width s a q := mul_nonneg hs.le (Real.sqrt_nonneg _)
  have h := (volume : Measure Cross).addHaar_real_closedBall v hp
  have he (t : ℝ) : Real.sqrt (max t 0) ^ 8 = max t 0 ^ 4 := by
    rw [show (8:ℕ) = 2*4 by norm_num,pow_mul,Real.sq_sqrt (le_max_right _ _)]
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume v _, h,
    show Module.finrank ℝ Cross = 8 by simp [Cross], width,mul_pow,he]
  unfold omega8 profile
  ring

private theorem along_axis (z y : Space) {s : ℝ} (hs : 0 < s) (t : ℝ)
    (P : Space ≃ᵐ ℝ × Cross) (hP : MeasurePreserving P)
    (hz : ∀ w, ⟪z,w⟫ = ‖z‖ * (P w).1)
    (hd : ∀ a b, dist a b ^ 2 = ((P a).1 - (P b).1)^2 + dist (P a).2 (P b).2 ^ 2) :
    (∫ w in ball y s, osc (t*⟪z,w⟫)) =
      ∫ q : ℝ, (((omega8 * s^8 * profile (((P y).1-q)/s)):ℝ):ℂ) *
        osc (t*(‖z‖ * q)) := by
  let F (w : Space) := (ball y s).indicator (fun w => osc (t*⟪z,w⟫)) w
  have hF : Integrable F := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    have hi : Integrable (fun _ : Space => (1:ℝ)) (volume.restrict (ball y s)) :=
      integrableOn_const measure_ball_lt_top.ne
    refine hi.mono' ?_ ?_
    · unfold osc
      fun_prop
    · exact Filter.Eventually.of_forall fun w => (osc_unit _).le
  let G (p : ℝ × Cross) := F (P.symm p)
  have hG : Integrable G := (hP.symm P).integrable_comp_of_integrable hF
  rw [← integral_indicator measurableSet_ball, ← (hP.symm P).integral_comp' F]
  change (∫ p, G p ∂volume.prod volume) = _
  rw [integral_prod _ hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  let A := ball (P y).2 (width s (P y).1 q)
  have hv : 0 ≤ width s (P y).1 q := mul_nonneg hs.le (Real.sqrt_nonneg _)
  have he : (fun v => G (q,v)) = A.indicator (fun _ => osc (t*(‖z‖*q))) := by
    ext1 v
    have hiff : P.symm (q,v) ∈ ball y s ↔ v ∈ A := by
      rw [mem_ball,dist_comm, ← sq_lt_sq₀ dist_nonneg hs.le,hd,P.apply_symm_apply]
      change ((P y).1 - q)^2 + dist (P y).2 v ^ 2 < s^2 ↔
        dist v (P y).2 < width s (P y).1 q
      rw [dist_comm v, ← sq_lt_sq₀ dist_nonneg hv,width_sq hs,lt_max_iff]
      constructor
      · intro h
        exact Or.inl (by linarith)
      · rintro (h|h)
        · linarith
        · linarith [sq_nonneg (dist (P y).2 v)]
    simp only [G,F,indicator,hiff,hz,P.apply_symm_apply]
  dsimp only
  rw [he,integral_indicator (show MeasurableSet A from measurableSet_ball),
    setIntegral_const,Complex.real_smul]
  unfold A
  rw [width_volume hs]

theorem projection (z y : Space) {s : ℝ} (hs : 0 < s) (hz : 0 < ‖z‖) (t : ℝ) :
    (∫ w in ball y s, osc (t*⟪z,w⟫)) =
      ∫ u : ℝ, osc (t*u) * (density y s z u : ℂ) := by
  obtain ⟨P,hP,he,hd⟩ := coordinates z
  rw [along_axis z y hs t P hP he hd]
  let F (q : ℝ) := (((omega8 * s^8 * profile (((P y).1-q)/s)):ℝ):ℂ) *
    osc (t*(‖z‖ * q))
  trans ∫ u : ℝ, F (u / ‖z‖) / (‖z‖:ℂ)
  · change (∫ q, F q) = _
    rw [integral_div,Measure.integral_comp_div F,abs_of_pos hz,Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have e : ((P y).1 - u / ‖z‖) / s = (⟪y,z⟫ - u) / (s*‖z‖) := by
    rw [real_inner_comm z y, he y]
    field_simp
    <;> ring
  simp only [F,density,e,mul_div_cancel₀ _ hz.ne']
  push_cast
  ring

end FiniteBorsuk.Height.Incidence
