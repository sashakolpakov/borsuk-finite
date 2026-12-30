import FiniteBorsuk.HeightProjectCost
import FiniteBorsuk.HeightIncidenceSlices

/-!
Principal estimate in §7.2. Only the values of the input functions
on the fine patches enter the lower bound.
-/
noncomputable section
open Set MeasureTheory PointCount Scales
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height
open Thin

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {i : ℕ} {x y : Space} (d : ι → Mass (i+1)) (f : ι → Space → ℝ)

structure Majorizes (i : ℕ) (x : Space) (f g : Space → ℝ) : Prop where
  meas : Measurable g
  range : ∀ z, g z ∈ Icc (0:ℝ) 1
  lower : ∀ z ∈ finePatch i x, f z ≤ g z

theorem Majorizes.thin_le {f g : Space → ℝ} (hg : Majorizes i x f g)
    (p : Mass (i+1)) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) (z : Space) :
    actual x p f z ≤ g z := by
  by_cases h : z ∈ finePatch i x
  · exact (actual_le x p f (fun z => (hf z).1) z).2.trans (hg.lower z h)
  rw [actual,indicator_of_notMem h]
  exact (hg.range z).1

theorem principal_lower (law : Coupling ι)
    (hd : Measurable (Function.uncurry (projected d)))
    (mf : ∀ u, Measurable (f u)) (hf : ∀ u z, f u z ∈ Icc (0:ℝ) 1)
    (mass : ∀ u j, (d u).val j = ∫ z in sideBox (i+1) j, f u z)
    (hx : x ∈ goodCenters i (projected d)) (hy : y ∈ goodCenters i (projected d))
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0)
    {g h : ι → Space → ℝ} (hg : ∀ u, Majorizes i x (f u) (g u))
    (hh : ∀ v, Majorizes i y (f v) (h v)) :
    law.lam * (41/10^18) * s i ^ 17 ≤
      law.total (fun a b => pairMass incidence (g a) (h b)) := by
  have cx := (test_goodCenters hd hx).1
  have cy := (test_goodCenters hd hy).1
  have lx := small_ball_core cx
  have ly := small_ball_core cy
  have lower := survival d (slices x y (s i) (s_pos i) lx ly) incidence law
    (slices_le_incidence _ _ _ _ lx ly) hd hx hy hne ho
  apply undo_projection law _ _ lower
  intro u v
  refine le_trans (replacement cx cy ho (mf u) (mf v) (hf u) (hf v) (mass u) (mass v)) ?_
  apply integral_mono
    (pair_integrable (actual_meas x (d u) (f u) (mf u)) (actual_meas y (d v) (f v) (mf v))
      (actual_range _ _ _ (hf u)) (actual_range _ _ _ (hf v)))
    (pair_integrable (hg u).meas (hh v).meas (hg u).range (hh v).range)
  exact fun z => mul_le_mul ((hg u).thin_le _ (hf u) z.1) ((hh v).thin_le _ (hf v) z.2)
    (actual_range _ _ _ (hf v) z.2).1 ((hg u).range _).1

end FiniteBorsuk.Height
