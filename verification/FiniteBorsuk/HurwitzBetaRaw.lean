module

public import FiniteBorsuk.HurwitzSplit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Squared polar radii for a quaternionic coordinate and its complement

Write u and v for the squared radii in dimensions four and sixteen.
On the annulus the variables t = u + v and r = u / t separate, with
density proportional to t⁹ r (1 − r)⁷.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set

namespace FiniteBorsuk.Hurwitz.Lattice.Beta

private lemma square_integral (d : ℕ) (g : ℝ → ℝ) :
    (∫ r in Ioi (0:ℝ), r^(2*d+1) * g (r^2)) =
      (1/2:ℝ) * ∫ u in Ioi (0:ℝ), u^d * g u := by
  rw [← integral_comp_rpow_Ioi (fun u => u^d * g u) (by norm_num : (2:ℝ) ≠ 0),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  norm_num [Real.rpow_two,smul_eq_mul,pow_add,pow_mul]
  ring

def radialMass : ℝ := (∫ t in Icc (1/4:ℝ) 1, t^9)

def mass : ℝ := (2 * (volume : Measure Arch).real (ball 0 1)) *
  (8 * (volume : Measure Tail).real (ball 0 1)) * radialMass

private lemma arch_integral (g : ℝ → ℝ) :
    (∫ z : Arch, g (‖z‖^2)) =
      (2 * (volume : Measure Arch).real (ball 0 1)) * ∫ u in Ioi (0:ℝ), u * g u := by
  rw [integral_fun_norm_addHaar volume (fun r => g (r^2)),
    show Module.finrank ℝ Arch = 4 by simp [Arch],nsmul_eq_mul,smul_eq_mul]
  simp only [smul_eq_mul]
  rw [square_integral 1 g]
  simp only [pow_one]
  push_cast
  ring

private lemma tail_integral (g : ℝ → ℝ) :
    (∫ w : Tail, g (‖w‖^2)) =
      (8 * (volume : Measure Tail).real (ball 0 1)) * ∫ v in Ioi (0:ℝ), v^7 * g v := by
  rw [integral_fun_norm_addHaar volume (fun r => g (r^2)),
    show Module.finrank ℝ Tail = 16 by simp [Tail],nsmul_eq_mul,smul_eq_mul]
  simp only [smul_eq_mul]
  rw [square_integral 7 g]
  push_cast
  ring

def value (f : ℝ → ℝ) (u v : ℝ) :=
  if u + v ∈ Icc (1/4:ℝ) 1 then f (u / (u + v)) else 0

private def domain := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ∈ Icc (1/4:ℝ) 1}

private def kernel (f : ℝ → ℝ) (u t : ℝ) :=
  domain.indicator (fun p => p.1 * (p.2 - p.1)^7 * f (p.1/p.2)) (u,t)

private lemma kernel_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (Function.uncurry (kernel f))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hm : MeasurableSet domain :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurable_snd measurableSet_Icc))
  have hsub : domain ⊆ (Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) 1) := by
    rintro p ⟨hp,ht,h⟩
    exact ⟨⟨hp.le,ht.le.trans h.2⟩,h⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 * (p.2-p.1)^7 * f (p.1/p.2))
      (Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) 1) := by
    refine ContinuousOn.mul (by fun_prop) (hf.comp_continuousOn ?_)
    apply continuous_fst.continuousOn.div continuous_snd.continuousOn
    intro p hp
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hp.2.1).ne'
  exact ((hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    hsub).integrable_indicator hm

private lemma shear (f : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), u * ∫ v in Ioi (0:ℝ), v^7 * value f u v) =
      ∫ u, ∫ t, kernel f u t := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [← integral_add_left_eq_self (kernel f u) u]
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
    (∫ u, kernel f u t) = (Icc (1/4:ℝ) 1).indicator
      (fun a => a^9 * ∫ r in (0:ℝ)..1, r * (1-r)^7 * f r) t := by
  by_cases ht : t ∈ Icc (1/4:ℝ) 1
  · have hpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1
    rw [indicator_of_mem ht]
    let g := fun u : ℝ => u * (t-u)^7 * f (u/t)
    have he : (fun u => kernel f u t) = (Ioo (0:ℝ) t).indicator g := by
      funext u
      simp only [kernel,domain,indicator,g,ht,mem_ofPred_eq,mem_Ioo,and_true]
    change (∫ u, (fun x => kernel f x t) u) = _
    rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hpos.le]
    have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g t
    rw [mul_zero,mul_one,smul_eq_mul] at hs
    rw [← hs,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [g]
    rw [mul_div_cancel_left₀ _ hpos.ne']
    ring
  · rw [indicator_of_notMem ht]
    simp only [kernel,domain,indicator,mem_ofPred_eq,ht,and_false,ite_false,integral_zero]

lemma join_integral (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ z : Arch, ∫ w : Tail, value f (‖z‖^2) (‖w‖^2)) =
      mass * ∫ r in (0:ℝ)..1, r * (1-r)^7 * f r := by
  rw [arch_integral (fun u => ∫ w : Tail, value f u (‖w‖^2))]
  simp_rw [tail_integral (value f _)]
  have hmul (u : ℝ) : u * ((8 * (volume : Measure Tail).real (ball 0 1)) *
      ∫ v in Ioi (0:ℝ), v^7 * value f u v) =
      (8 * (volume : Measure Tail).real (ball 0 1)) *
      (u * ∫ v in Ioi (0:ℝ), v^7 * value f u v) := mul_left_comm _ _ _
  simp_rw [hmul]
  rw [integral_const_mul,shear,integral_integral_swap (f := kernel f) (kernel_integrable f hf)]
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc,integral_mul_const,mass,radialMass]
  ring

lemma integral_one :
    (∫ r in (0:ℝ)..1, r * (1-r)^7 * 1) = 1/72 := by
  have h (r : ℝ) : r * (1-r)^7 * 1 = (1-r)^7 - (1-r)^8 := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun r : ℝ => (1-r)^7)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun r : ℝ => (1-r)^8)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r^7) 1,
    intervalIntegral.integral_comp_sub_left (fun r : ℝ => r^8) 1,
    integral_pow,integral_pow]
  norm_num

end FiniteBorsuk.Hurwitz.Lattice.Beta
