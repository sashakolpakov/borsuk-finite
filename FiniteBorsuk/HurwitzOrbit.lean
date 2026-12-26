module

public import FiniteBorsuk.HurwitzSplit

/-!
# Averaging on the quaternionic annulus

Choose the radius of the first point, then turn the first axis by a
Haar-distributed quaternionic frame. Rotating the independent second
point by the same frame preserves the annulus and the joint law.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open FiniteBorsuk.RealTransfer.System (radii radii_ae)
open scoped Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice

theorem orbit_integral (G : E → ℂ) (hm : Measurable G) (hb : ∀ x, ‖G x‖ ≤ 1) :
    (∫ x, G x ∂annulusLaw) =
      ∫ r, ∫ g, G (Frame.rotate g (r • (Frame.axis 0).val))
        ∂Frame.law ∂(radii 19 : Measure ℝ) := by
  have hi : Integrable (fun p : Polar => G (polarPoint p))
      (angular.prod (radii 19 : Measure ℝ)) :=
    Integrable.of_bound (hm.comp continuous_polarPoint.measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => hb _)
  rw [← polarPoint_preserving.map_eq,
    integral_map polarPoint_preserving.measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ p : Polar, G (polarPoint p) ∂angular.prod (radii 19 : Measure ℝ)) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [radii_ae 19] with r hr
  have hp := Frame.orbit_preserving (Frame.axis 0)
  have hm' : Measurable (fun x : S => G (polarPoint (x,r))) :=
    hm.comp (continuous_polarPoint.measurable.comp (measurable_id.prodMk measurable_const))
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm'.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [polarPoint_eq (x := (Frame.act g (Frame.axis 0),r)) hr,map_smul]
  rfl

theorem orbit_split (F : E × E → ℂ) (hm : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    (∫ p, F p ∂annulusLaw.prod annulusLaw) =
      ∫ r, ∫ g, ∫ y, F (Frame.rotate g (r • (Frame.axis 0).val),Frame.rotate g y)
        ∂annulusLaw ∂Frame.law ∂(radii 19 : Measure ℝ) := by
  let G (x : E) := ∫ y, F (x,y) ∂annulusLaw
  have hm' : Measurable G :=
    (hm.stronglyMeasurable.integral_prod_right (ν := annulusLaw)
      (f := fun x y => F (x,y))).measurable
  have hb' (x : E) : ‖G x‖ ≤ 1 := by
    simpa [G] using norm_integral_le_of_norm_le_const (μ := annulusLaw)
      (f := fun y => F (x,y)) (Eventually.of_forall fun y => hb (x,y))
  have hi : Integrable F (annulusLaw.prod annulusLaw) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  rw [integral_prod F hi]
  refine (orbit_integral G hm' hb').trans ?_
  refine integral_congr_ae (Eventually.of_forall fun r =>
    integral_congr_ae (Eventually.of_forall fun g => ?_))
  exact ((rotation_preserving (Frame.rotate g)).integral_comp
    (Frame.rotate g).toMeasurableEquiv.measurableEmbedding
      (fun y => F (Frame.rotate g (r • (Frame.axis 0).val),y))).symm

end FiniteBorsuk.Hurwitz.Lattice
