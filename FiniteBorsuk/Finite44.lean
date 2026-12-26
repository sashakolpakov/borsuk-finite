import FiniteBorsuk.RealMajor
import FiniteBorsuk.RealMoment
import FiniteBorsuk.RealAngular

/-!
# Finite Euclidean diameter obstructions starting in dimension 44

The latitude density and radial Fourier inversion evaluate the scalar
moment on the shell. This supplies the last analytic identity needed
for the transfer. The conclusions have no analytic hypotheses.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification
open FiniteBorsuk.RealCap
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System

private theorem integrate_radii (f g : Observable) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) :
    (∫ r : ℝ × ℝ, ∫ p, f (p.1,r.1) * g (p.2,r.2)
      ∂OrthogonalIncidence.measure (axis 0) (axis 1)
      ∂(radii 7 : Measure ℝ).prod (radii 7 : Measure ℝ)) = incidenceMoment f g := by
  let F (z : (ℝ × ℝ) × S × S) := f (z.2.1,z.1.1) * g (z.2.2,z.1.2)
  have hm : Measurable F :=
    (hf.comp (measurable_snd.fst.prodMk measurable_fst.fst)).mul
      (hg.comp (measurable_snd.snd.prodMk measurable_fst.snd))
  have hi : Integrable F (((radii 7 : Measure ℝ).prod (radii 7 : Measure ℝ)).prod
      (OrthogonalIncidence.measure (axis 0) (axis 1))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, F, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _)).trans (hg1 _)
  refine (integral_prod F hi).symm.trans ((integral_prod_symm F hi).trans ?_)
  exact integral_congr_ae (Eventually.of_forall fun p =>
    integral_prod_mul (fun r => f (p.1,r)) (fun r => g (p.2,r)))

theorem moment_formula : MomentFormula := by
  intro f g hf hg hf1 hg1
  let H (z : ℝ × ℝ × ℝ) := angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2
  have he : moment f g = oscillatory H := funext (angular_oscillation f g hf hg hf1 hg1)
  have hfm (r : ℝ) : Measurable (fun x => f (x,r)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hgm (s : ℝ) : Measurable (fun y => g (y,s)) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have hc (r s : ℝ) : Continuous (fun a => H (r,s,a)) :=
    angularAverage_continuous (hfm r) (hgm s) (fun _ => hf1 _) (fun _ => hg1 _)
  have hb (z : ℝ × ℝ × ℝ) : |H z| ≤ 1 :=
    angularAverage_bound (hfm z.1) (hgm z.2.1) (fun _ => hf1 _) (fun _ => hg1 _) _
  have hi : Integrable (oscillatory H) := he ▸ moment_integrable hf hg hf1 hg1
  rw [he, radial_inversion H (angularAverage_measurable hf hg) hb hc hi]
  rw [integral_complex_ofReal]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ (integrate_radii f g hf hg hf1 hg1)
  exact integral_congr_ae (Eventually.of_forall fun p =>
    angularAverage_zero (hfm p.1) (hgm p.2) (fun _ => hf1 _) (fun _ => hg1 _))

end FiniteBorsuk.RealTransfer.System

namespace FiniteBorsuk
open RealTransfer

/-- For every k, some finite subset of Euclidean (44+k)-space cannot be
covered by 45+k subsets of strictly smaller diameter. -/
theorem finite_borsuk (k : ℕ) : Augment.Obstruction (44+k) (45+k) := by
  obtain ⟨A⟩ := exists_system (show 7 ≤ 9 by decide)
  let _ : MeasurableSpace A.Params := borel _
  let _ : BorelSpace A.Params := ⟨rfl⟩
  exact A.real_nine A.riemann_proved A.major_proved
    (A.formula_from_moments System.moment_formula) k

theorem finite_dim_44 :
    ∃ S : Set (EuclideanSpace ℝ (Fin 44)), S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin 45 → Set (EuclideanSpace ℝ (Fin 44)), (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S :=
  finite_borsuk 0

end FiniteBorsuk
