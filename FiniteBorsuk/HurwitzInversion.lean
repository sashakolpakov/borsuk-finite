module

public import FiniteBorsuk.HurwitzZeroSlice
public import FiniteBorsuk.HurwitzSectionInversion
public import FiniteBorsuk.HurwitzSectionMoment
public import FiniteBorsuk.HurwitzExtension

/-!
# Quaternionic Fourier inversion on the order-five shell

After rotating the first point to a coordinate line, the phase
depends only on four coordinates of the second point. Fourier
inversion sets these coordinates to zero. The remaining sixteen
coordinates give exactly the required orthogonal frame distribution.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped Classical NNReal

namespace FiniteBorsuk.Hurwitz.Lattice

theorem moment_measurable {X : Type*} [MeasurableSpace X] {f g : X → Polar → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : X × Arch => polarMoment (f z.1) (g z.1) z.2) := by
  let F (z : (X × Arch) × (Polar × Polar)) :=
    polarWave z.1.2 z.2.1 z.2.2 * (f z.1.1 z.2.1 : ℂ) * (g z.1.1 z.2.2 : ℂ)
  have hm : Measurable F :=
    ((polarWave_continuous.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (Complex.continuous_ofReal.measurable.comp
        (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)))).mul
          (Complex.continuous_ofReal.measurable.comp
            (hg.comp (measurable_fst.fst.prodMk measurable_snd.snd)))
  exact (hm.stronglyMeasurable.integral_prod_right (f := fun p x => F (p,x))
    (ν := (polarLaw : Measure Polar).prod (polarLaw : Measure Polar))).measurable

theorem polar_integrable {f g : Polar → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) :
    Integrable (polarMoment f g) := by
  have hm' := measurable_moment hf hg
  obtain ⟨M,hM,hb⟩ := polar_bound
  exact hM.mono' hm'.aestronglyMeasurable (Eventually.of_forall (hb f g hf hg hf' hg'))

open SectionIntegral

def normalization : ℝ≥0 := ⟨constant / vol, (div_pos constant_pos vol_pos).le⟩

theorem normalization_pos : 0 < normalization := div_pos constant_pos vol_pos

theorem test_formula : TestFormula normalization := by
  intro F G hF hG hf hg
  have hi := polar_integrable (hF.measurable.comp continuous_polarPoint.measurable)
    (hG.measurable.comp continuous_polarPoint.measurable)
    (fun x => hf _) (fun x => hg _)
  have he := section_inversion F G hF hG hf hg _ (hi.const_mul (vol:ℂ))
    (section_moment F G hF hG hf hg)
  rw [integral_const_mul, section_zero F G hF hG hf hg] at he
  change _ = (↑(constant / vol : ℝ) : ℂ) * (incidenceValue F G : ℂ)
  rw [Complex.ofReal_div, div_mul_eq_mul_div, ← he]
  have hv : (vol:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr vol_pos.ne'
  exact (mul_div_cancel_left₀ _ hv).symm

theorem real_inversion : RealFormula normalization := real_of_test test_formula

end FiniteBorsuk.Hurwitz.Lattice
