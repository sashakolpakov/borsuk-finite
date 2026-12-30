module

public import FiniteBorsuk.RankCapProfile
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integration in two orthogonal blocks of even real dimension

We first integrate the squared radii in dimensions 2(u+1) and 2(v+1).
On an annulus their sum t separates from the relative weight r of the
first block, with joint density proportional to t^(u+v+1) r^u (1-r)^v.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set

namespace FiniteBorsuk.RankCap.Beta

private lemma square_integral (d : ℕ) (g : ℝ → ℝ) :
    (∫ r in Ioi (0:ℝ), r^(2*d+1) * g (r^2)) =
      (1/2:ℝ) * ∫ u in Ioi (0:ℝ), u^d * g u := by
  rw [← integral_comp_rpow_Ioi (fun u => u^d * g u) (by norm_num : (2:ℝ) ≠ 0),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  norm_num [Real.rpow_two,smul_eq_mul,pow_add,pow_mul]
  ring


variable (p : Beta)

def radialMass : ℝ := ∫ t in Icc (1/4:ℝ) 1, t^(p.u+p.v+1)

def coeff (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] : ℝ :=
  (Module.finrank ℝ W:ℝ)/2 * (volume : Measure W).real (ball 0 1)

private lemma block_integral {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [Nontrivial W] {d : ℕ} (hd : Module.finrank ℝ W = 2*d+2) (g : ℝ → ℝ) :
    (∫ w : W, g (‖w‖^2)) = coeff W * ∫ u in Ioi (0:ℝ), u^d * g u := by
  rw [integral_fun_norm_addHaar volume (fun r => g (r^2)), coeff,
    hd,nsmul_eq_mul,smul_eq_mul]
  simp only [smul_eq_mul,show 2*d+2-1 = 2*d+1 by omega]
  rw [square_integral d g]
  ring

def value (f : ℝ → ℝ) (u v : ℝ) :=
  if u + v ∈ Icc (1/4:ℝ) 1 then f (u / (u + v)) else 0

private def domain := {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ∈ Icc (1/4:ℝ) 1}

private def kernel (f : ℝ → ℝ) (u t : ℝ) :=
  domain.indicator (fun z => z.1^p.u * (z.2 - z.1)^p.v * f (z.1/z.2)) (u,t)

private lemma kernel_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (Function.uncurry (kernel p f))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : MeasurableSet domain :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurable_snd measurableSet_Icc))
  have hsub : domain ⊆ (Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) 1) := by
    rintro p ⟨hp,ht,h⟩
    exact ⟨⟨hp.le,ht.le.trans h.2⟩,h⟩
  have hc : ContinuousOn (fun z : ℝ × ℝ => z.1^p.u * (z.2-z.1)^p.v * f (z.1/z.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) 1) := by
    refine ContinuousOn.mul (by fun_prop) (hf.comp_continuousOn ?_)
    apply continuous_fst.continuousOn.div continuous_snd.continuousOn
    intro z hp
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hp.2.1).ne'
  exact ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    hsub).integrable_indicator hm

private lemma shear (f : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), u^p.u * ∫ v in Ioi (0:ℝ), v^p.v * value f u v) =
      ∫ u, ∫ t, kernel p f u t := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [← integral_add_left_eq_self (kernel p f u) u]
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi 0 from hu),← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    by_cases hv : 0 < v <;>
      simp [kernel,domain,indicator,mem_Ioi,hu,hv,value,mul_assoc,mul_ite]
  · rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
    simp [kernel,domain,indicator,hu]

private lemma slice (f : ℝ → ℝ) (t : ℝ) :
    (∫ u, kernel p f u t) = (Icc (1/4:ℝ) 1).indicator
      (fun a => a^(p.u+p.v+1) * ∫ r in (0:ℝ)..1, r^p.u * (1-r)^p.v * f r) t := by
  by_cases ht : t ∈ Icc (1/4:ℝ) 1
  · have hpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1
    rw [indicator_of_mem ht]
    let g := fun u : ℝ => u^p.u * (t-u)^p.v * f (u/t)
    have he : (fun u => kernel p f u t) = (Ioo (0:ℝ) t).indicator g := by
      funext u
      simp only [kernel,domain,indicator,g,ht,mem_ofPred_eq,mem_Ioo,and_true]
    change (∫ u, (fun x => kernel p f x t) u) = _
    rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hpos.le]
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t
    rw [mul_zero,mul_one,smul_eq_mul] at hs
    rw [← hs,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [g]
    rw [mul_div_cancel_left₀ _ hpos.ne']
    rw [show t-t*r = t*(1-r) by ring, mul_pow, mul_pow, pow_add, pow_add, pow_one]
    ring
  · rw [indicator_of_notMem ht]
    simp only [kernel,domain,indicator,mem_ofPred_eq,ht,and_false,ite_false,integral_zero]


theorem join_integral {Z W : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [Nontrivial Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    (hz : Module.finrank ℝ Z = 2*p.u+2) (hw : Module.finrank ℝ W = 2*p.v+2)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z : Z, ∫ w : W, value f (‖z‖^2) (‖w‖^2)) =
      coeff Z * coeff W * p.radialMass * ∫ r in (0:ℝ)..1, r^p.u * (1-r)^p.v * f r := by
  rw [block_integral hz (fun u => ∫ w : W, value f u (‖w‖^2))]
  simp_rw [block_integral hw (value f _)]
  have hmul (u : ℝ) : u^p.u * (coeff W *
      ∫ v in Ioi (0:ℝ), v^p.v * value f u v) = coeff W *
      (u^p.u * ∫ v in Ioi (0:ℝ), v^p.v * value f u v) := mul_left_comm _ _ _
  simp_rw [hmul]
  rw [integral_const_mul,shear,integral_integral_swap (f := kernel p f) (kernel_integrable p f hf)]
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc,integral_mul_const,radialMass]
  ring

end FiniteBorsuk.RankCap.Beta
