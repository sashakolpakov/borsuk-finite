module

public import FiniteBorsuk.HeightArcBalls
public import FiniteBorsuk.HeightMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
Rotated coordinates for the two balls. Reflections put the centers
on the first two axes, followed by an explicit volume-preserving
reordering of the nine usual coordinates.
-/
@[expose] public noncomputable section
open MeasureTheory Metric Set WithLp
open scoped RealInnerProductSpace Classical
namespace FiniteBorsuk.HeightArc.Smooth
open Height

abbrev Block := ℝ × E × ℝ
abbrev Rotation := Space ≃ₗᵢ[ℝ] Space

def spine (i : Fin 9) (r : ℝ) : Space := EuclideanSpace.single i r

set_option maxHeartbeats 500000 in
theorem align {x y : Space} (hp : ⟪x,y⟫ = 0) :
    ∃ U : Rotation, U x = spine 0 ‖x‖ ∧ U y = spine 1 ‖y‖ := by
  let u := spine 0 ‖x‖
  let v := spine 1 ‖y‖
  have hu : ‖x‖ = ‖u‖ := by simp [u,spine]
  have hv : ‖y‖ = ‖v‖ := by simp [v,spine]
  have huv : ⟪u,v⟫ = 0 := by simp [u,v,spine,EuclideanSpace.inner_single_left]
  let A : Rotation := (Submodule.span ℝ {x-u})ᗮ.reflection
  let B : Rotation := (Submodule.span ℝ {A y-v})ᗮ.reflection
  have e : A x = u := Submodule.reflection_sub hu
  have g : B u = u := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,huv,sub_zero]
    rw [← e,A.inner_map_map,hp]
  have e' : ‖A y‖ = ‖v‖ := (A.norm_map y).trans hv
  have f : B (A y) = v := Submodule.reflection_sub e'
  exact ⟨A.trans B,(congrArg B e).trans g,f⟩

def raw : Space ≃ᵐ Block :=
  (MeasurableEquiv.toLp 2 (Fin 9 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0).trans
          (((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.toLp 2 (Fin 7 → ℝ))).trans MeasurableEquiv.prodComm))))

def flipBlock : Block ≃ᵐ Block :=
  (MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)))

def leftMap (U : Rotation) : Space ≃ᵐ Block := U.toMeasurableEquiv.trans raw
def rightMap (U : Rotation) : Space ≃ᵐ Block := (leftMap U).trans flipBlock

private theorem raw_volume : MeasurePreserving raw := by
  have h : MeasurePreserving (Prod.swap : ℝ × E → E × ℝ) :=
    Measure.measurePreserving_swap
  have h₂ := (h.comp ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 7)))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 8 => ℝ) 0)
  exact (((MeasurePreserving.id (volume : Measure ℝ)).prod h₂).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 9 => ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin 9))

theorem left_volume (U : Rotation) : MeasurePreserving (leftMap U) :=
  raw_volume.comp U.measurePreserving

theorem right_volume (U : Rotation) : MeasurePreserving (rightMap U) := by
  have h : MeasurePreserving flipBlock :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
      (Measure.measurePreserving_swap.comp ((measurePreserving_prodAssoc
        (volume : Measure ℝ) (volume : Measure E) volume).symm MeasurableEquiv.prodAssoc))
  exact h.comp (left_volume U)

private def rest (x : Space) : E := toLp 2 (fun i : Fin 7 => x i.succ.succ)

private theorem raw_apply (x : Space) : raw x = (x 0,rest x,x 1) := by
  change (x 0, toLp 2 (fun i : Fin 7 => x ((0 : Fin 9).succAbove ((0 : Fin 8).succAbove i))),
      x ((0 : Fin 9).succAbove 0)) = _
  simp [rest]

private theorem raw_inner (x y : Space) :
    ⟪x,y⟫ = (raw x).1*(raw y).1 + (raw x).2.2*(raw y).2.2 + ⟪(raw x).2.1,(raw y).2.1⟫ := by
  rw [raw_apply,raw_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  change y 0*x 0 + (y 1*x 1 + (∑ i : Fin 7, y i.succ.succ * x i.succ.succ)) = _
  rw [mul_comm (y 0),mul_comm (y 1),add_assoc]
  rfl

theorem cross (U : Rotation) (x y : Space) :
    ⟪x,y⟫ = (leftMap U x).1*(rightMap U y).2.2 +
      (rightMap U y).1*(leftMap U x).2.2 + ⟪(leftMap U x).2.1,(rightMap U y).2.1⟫ := by
  rw [← U.inner_map_map x y,raw_inner,mul_comm (raw (U x)).2.2]
  rfl

def metricSq (z w : Block) : ℝ :=
  (z.1-w.1)^2+(z.2.2-w.2.2)^2+dist z.2.1 w.2.1^2

private theorem raw_metric (x y : Space) : dist x y^2 = metricSq (raw x) (raw y) := by
  have e : rest (x-y) = rest x - rest y := by ext; rfl
  rw [dist_eq_norm,←real_inner_self_eq_norm_sq,raw_inner,metricSq,raw_apply,raw_apply,raw_apply]
  simp only [e,real_inner_self_eq_norm_sq,dist_eq_norm,PiLp.sub_apply,pow_two]

theorem left_metric (U : Rotation) (x y : Space) :
    dist x y^2 = metricSq (leftMap U x) (leftMap U y) := by
  rw [← U.isometry.dist_eq x y,raw_metric]
  rfl

theorem right_metric (U : Rotation) (x y : Space) :
    dist x y^2 = metricSq (rightMap U x) (rightMap U y) := by
  rw [left_metric U,metricSq,add_comm ((_ - _)^2)]
  rfl

theorem left_axis (U : Rotation) {x : Space} (h : U x = spine 0 ‖x‖) :
    leftMap U x = (‖x‖,0,0) := by
  change raw (U x) = _
  rw [h,raw_apply]
  ext <;> simp [spine,rest]

theorem right_axis (U : Rotation) {y : Space} (h : U y = spine 1 ‖y‖) :
    rightMap U y = (‖y‖,0,0) := by
  change flipBlock (raw (U y)) = _
  rw [h,raw_apply]
  change ((spine 1 ‖y‖) 1,rest (spine 1 ‖y‖),(spine 1 ‖y‖) 0) = _
  ext <;> simp [spine,rest]
  rename_i i
  intro he
  have hex27 : i.val + 1 + 1 = 1 := congrArg Fin.val he
  omega

structure BallWeight (x : Space) (s : ℝ) (f : Space → ℂ) : Prop where
  measurable : Measurable f
  bounded : ∃ b : ℝ, ∀ z, ‖f z‖ ≤ b
  zero : ∀ z ∉ closedBall x (radius s), f z = 0

def pull (P : Space ≃ᵐ Block) (f : Space → ℂ) : Sheet :=
  fun a z u => f (P.symm (a,z,u))

variable {f : Space → ℂ} {x : Space} {s : ℝ} {P : Space ≃ᵐ Block}

theorem components (hp : P x = (‖x‖,0,0))
    (hd : ∀ z, dist z x^2 = metricSq (P z) (P x)) {z : Block}
    (hz : P.symm z ∈ closedBall x (radius s)) :
    z.1 ∈ interval s ‖x‖ ∧ z.2.1 ∈ closedBall (0:E) (radius s) ∧
      z.2.2 ∈ Icc (-(radius s)) (radius s) := by
  have h := hd (P.symm z)
  rw [hp,P.apply_symm_apply,metricSq,sub_zero] at h
  rw [mem_closedBall] at hz
  have h₀ := dist_nonneg (x:=P.symm z) (y:=x)
  have e := pow_le_pow_left₀ h₀ hz 2
  rw [h] at e
  have hr := h₀.trans hz
  have a : |z.1-‖x‖| ≤ radius s := by
    apply abs_le_of_sq_le_sq _ hr
    nlinarith only [e,sq_nonneg z.2.2,sq_nonneg (dist z.2.1 (0:E))]
  have b : dist z.2.1 (0:E) ≤ radius s := by
    apply le_of_sq_le_sq _ hr
    nlinarith only [e,sq_nonneg z.2.2,sq_nonneg (z.1-‖x‖)]
  have c : |z.2.2| ≤ radius s := by
    apply abs_le_of_sq_le_sq _ hr
    nlinarith only [e,sq_nonneg (z.1-‖x‖),sq_nonneg (dist z.2.1 (0:E))]
  exact ⟨⟨by linarith [(abs_le.mp a).1],by linarith [(abs_le.mp a).2]⟩,
    mem_closedBall.mpr b,abs_le.mp c⟩

theorem BallWeight.sheet (h : BallWeight x s f) (hp : P x = (‖x‖,0,0))
    (hd : ∀ z, dist z x^2 = metricSq (P z) (P x)) :
    SheetSupport s (pull P f) := by
  obtain ⟨b,hb⟩ := h.bounded
  refine ⟨h.measurable.comp P.symm.measurable,⟨b,fun _ _ _ => hb _⟩,?_⟩
  intro a z u he
  apply h.zero
  intro hz
  have hc := components (z:=(a,z,u)) hp hd hz
  exact he.elim (fun e => e hc.2.1) (fun e => e hc.2.2)

end FiniteBorsuk.HeightArc.Smooth
