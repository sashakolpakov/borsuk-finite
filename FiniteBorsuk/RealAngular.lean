import FiniteBorsuk.RealRepack
import FiniteBorsuk.RealDecay
import FiniteBorsuk.RealLatitude
import FiniteBorsuk.RealInversion
import FiniteBorsuk.RealRotation

/-!
# The angular contribution to the oscillatory integral

Reorder the two radial variables outside the two directions. On the
support of their law, the coordinates in the compact cube are the
actual rescaled coordinates. For fixed radii the phase only sees the
inner product of the two directions. Its latitude law supplies the
one-dimensional density used in Fourier inversion.
-/

noncomputable section

open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.RealCap
open scoped Classical

namespace FiniteBorsuk.RealTransfer.System

private abbrev directions := probability (volume : Measure E)
private abbrev radiusLaw : Measure ℝ := radii 8

private theorem group_radii (F : (S × ℝ) × S × ℝ → ℂ) (hf : Measurable F)
    (hb : ∀ x, ‖F x‖ ≤ 1) :
    (∫ y, ∫ x, F (x,y) ∂angularLaw ∂angularLaw) =
      ∫ p : ℝ × ℝ, ∫ q : S × S, F ((q.1,p.1),(q.2,p.2))
        ∂directions.prod directions ∂radiusLaw.prod radiusLaw := by
  unfold angularLaw
  have h := repack directions radiusLaw
  refine (integral_prod_symm F (integrable_unit hf hb)).symm.trans ?_
  refine (integro_swap h hf).symm.trans ?_
  exact integral_prod_symm _ (integrable_unit (hf.comp h.measurable) (fun _ => hb _))

private theorem lat_integral (k : ℝ → ℂ) (hk : Measurable k) :
    (∫ q : S × S, k (lat q) ∂directions.prod directions) =
      ∫ a : ℝ, k a * (latWeight a : ℂ) := by
  have hm : Measurable (fun a => ENNReal.ofReal (latWeight a)) :=
    latWeight_continuous.measurable.ennreal_ofReal
  unfold directions
  rw [← integral_map lat_continuous.measurable.aemeasurable hk.aestronglyMeasurable,
    lat_law, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [ENNReal.toReal_ofReal (latWeight_nonneg a), Complex.real_smul, mul_comm]

private theorem pointOf_dot {r s : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (u v : S) :
    pointOf (u,r) ⬝ᵥ pointOf (v,s) = r * s * lat (u,v) := by
  rw [pointOf_eq (y := (u,r)) hr, pointOf_eq (y := (v,s)) hs]
  rw [lat, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (r • u.val.ofLp) ⬝ᵥ (s • v.val.ofLp) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

private def angularIntegrand (f g : S × ℝ → ℝ) (t : ℝ) (p : (S × ℝ) × S × ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t * (pointOf p.1 ⬝ᵥ pointOf p.2 : ℝ)) *
    (f p.1 : ℂ) * (g p.2 : ℂ)

private theorem angularIntegrand_measurable {f g : S × ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (t : ℝ) : Measurable (angularIntegrand f g t) := by
  have h : Continuous (fun p : (S × ℝ) × S × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * t * (pointOf p.1 ⬝ᵥ pointOf p.2 : ℝ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((pointOf_continuous.comp continuous_fst).dotProduct
        (pointOf_continuous.comp continuous_snd))))
  exact (h.measurable.mul (Complex.continuous_ofReal.measurable.comp (hf.comp measurable_fst))).mul
    (Complex.continuous_ofReal.measurable.comp (hg.comp measurable_snd))

private theorem angularIntegrand_bound {f g : S × ℝ → ℝ}
    (hb : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1)
    (t : ℝ) (p : (S × ℝ) × S × ℝ) : ‖angularIntegrand f g t p‖ ≤ 1 := by
  simp [angularIntegrand, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg1 _)).trans (hb _)

/-- The average over the two directions at a fixed pair of radii. -/
private theorem direction_integral {f g : S → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) (k : ℝ → ℂ) (hk : Continuous k) :
    (∫ q : S × S, k (lat q) * (f q.1 : ℂ) * (g q.2 : ℂ) ∂directions.prod directions) =
      ∫ a : ℝ, k a * (angularAverage f g a : ℂ) * (latWeight a : ℂ) := by
  refine (angularAverage_integral hf hg hf1 hg1 k hk).trans ?_
  exact lat_integral (fun a => k a * (angularAverage f g a : ℂ))
    (hk.mul (Complex.continuous_ofReal.comp
      (angularAverage_continuous hf hg hf1 hg1))).measurable

/-- Disintegrate the weighted pair integral at a scalar Fourier parameter.
Both directional weights may be merely measurable. -/
theorem angular_oscillation (f g : S × ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) (t : ℝ) :
    (∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      (f x : ℂ) * (g y : ℂ) ∂angularLaw ∂angularLaw) =
    oscillatory (fun z : ℝ × ℝ × ℝ =>
      angularAverage (fun x => f (x,z.1)) (fun y => g (y,z.2.1)) z.2.2) t := by
  refine (group_radii (angularIntegrand f g t) (angularIntegrand_measurable hf hg t)
    (angularIntegrand_bound hb hg1 t)).trans ?_
  unfold oscillatory
  apply integral_congr_ae
  have hr : ∀ᵐ p ∂radiusLaw.prod radiusLaw, p.1 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (radii_ae 8)
  have hs : ∀ᵐ p ∂radiusLaw.prod radiusLaw, p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (radii_ae 8)
  filter_upwards [hr, hs] with p hp hp'
  let k (a : ℝ) := Complex.exp (2 * Real.pi * Complex.I * t * ((p.1 * p.2 * a : ℝ) : ℂ))
  have hk : Continuous k :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have h₁ : Measurable (fun x => f (x,p.1)) := hf.comp (measurable_id.prodMk measurable_const)
  have h₂ : Measurable (fun y => g (y,p.2)) := hg.comp (measurable_id.prodMk measurable_const)
  refine Eq.trans ?_ (direction_integral h₁ h₂ (fun x => hb (x,p.1)) (fun y => hg1 (y,p.2)) k hk)
  apply integral_congr_ae
  filter_upwards with q
  simp only [angularIntegrand, pointOf_dot hp hp', k]

end FiniteBorsuk.RealTransfer.System
