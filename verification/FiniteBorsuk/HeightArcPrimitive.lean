module

public import FiniteBorsuk.HeightArcBalls
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Single coordinate of the cube estimate. Integrate the difference from
the line average using the kernel below. Its squared row norm is at
most h/4, so each of nine primitives costs at most h/2 in L².
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal
namespace FiniteBorsuk.HeightArc.Smooth

def ramp (a h z u : ℝ) : ℂ :=
  (((if u ≤ z then 1 else 0 : ℝ) - (z-a)/h : ℝ) : ℂ)

variable {a h u z : ℝ}

theorem measurable_ramp (a h : ℝ) :
    Measurable (fun p : ℝ × ℝ => ramp a h p.1 p.2) := by
  apply Complex.continuous_ofReal.measurable.comp
  exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    measurable_const measurable_const).sub ((measurable_fst.sub_const a).div_const h)

theorem norm_ramp (hp : 0 < h) (hz : z ∈ Ico a (a+h)) (u : ℝ) :
    ‖ramp a h z u‖ ≤ 1 := by
  have hl : 0 ≤ (z-a)/h := div_nonneg (sub_nonneg.mpr hz.1) hp.le
  have hh : (z-a)/h ≤ 1 := (div_le_one hp).mpr (by linarith [hz.2])
  rw [ramp, Complex.norm_real, Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

theorem ramp_row (hp : 0 < h) (hz : z ∈ Ico a (a+h)) :
    (∫ r in Ico a (a+h), ‖ramp a h z r‖^2) ≤ h/4 := by
  let t := (z-a)/h
  let I := (Iic z).indicator (fun _ => (1:ℝ))
  have e (r : ℝ) : ‖ramp a h z r‖^2 = (1-2*t) * I r + t^2 := by
    rw [ramp, Complex.norm_real,Real.norm_eq_abs,sq_abs]
    by_cases hr : r ≤ z <;> simp [I,hr,t]
    ring
  have hI : Integrable I (volume.restrict (Ico a (a+h))) := by
    have : IsFiniteMeasure (volume.restrict (Ico a (a+h))) :=
      isFiniteMeasure_restrict.mpr (measure_Ico_lt_top.ne)
    exact (integrable_const (1:ℝ)).indicator measurableSet_Iic
  have hi : Ico a (a+h) ∩ Iic z = Icc a z := by
    ext r
    exact ⟨fun hy => ⟨hy.1.1,hy.2⟩,fun hy => ⟨⟨hy.1,hy.2.trans_lt hz.2⟩,hy.2⟩⟩
  have i : (∫ r in Ico a (a+h), I r) = z-a := by
    unfold I
    rw [setIntegral_indicator measurableSet_Iic,hi,
      setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hz.1)]
  have : IsFiniteMeasure (volume.restrict (Ico a (a+h))) :=
    isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
  simp_rw [e]
  rw [integral_add (hI.const_mul _) (integrable_const _),integral_const_mul,i,
    setIntegral_const,smul_eq_mul,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left hp.le]
  have ht : z-a = t*h := (div_mul_cancel₀ (z-a) hp.ne').symm
  rw [ht]
  nlinarith only [mul_nonneg (sq_nonneg (t-1/2)) hp.le]

/-- FTC version on half-open intervals, matching the height grid. -/
theorem primitive_ftc {f g : ℝ → ℂ} {b : ℝ} (ha : a ≤ b) (hg : Continuous g)
    (hd : ∀ r, HasDerivAt f (g r) r) :
    (∫ r in Ico a b, g r) = f b - f a := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hg.intervalIntegrable _ _)

/-- Integration by parts against a Fourier phase. The primitive is
zero on both faces, even for a merely measurable original weight. -/
theorem ramp_phase {ψ : ℝ → ℂ} {c : ℂ} (hp : 0 < h) (hu : u ∈ Ico a (a+h))
    (hd : ∀ r, HasDerivAt ψ (c*ψ r) r) :
    -c * (∫ r in Ico a (a+h), ramp a h r u * ψ r) =
      ψ u - (h:ℂ)⁻¹ * ∫ r in Ico a (a+h), ψ r := by
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have hI : Integrable ψ (volume.restrict (Ico a (a+h))) := hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  let R := fun r => ((r:ℝ) : ℂ) - a
  let G := fun r => R r * ψ r
  have hG : Continuous G := by unfold G R; fun_prop
  have hD (r : ℝ) : HasDerivAt G (ψ r + c * G r) r := by
    have hR : HasDerivAt R 1 r := by
      simpa only [Complex.ofReal_one] using
        ((hasDerivAt_id' r).ofReal_comp.sub_const (a:ℂ))
    convert hR.mul (hd r) using 1
    unfold G
    ring
  have hi := primitive_ftc (show a ≤ a+h by linarith)
    (show Continuous (fun r => ψ r + c*G r) by fun_prop) hD
  have hG' : Integrable G (volume.restrict (Ico a (a+h))) := hG.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [integral_add hI (hG'.const_mul c),integral_const_mul,
    show G (a+h) = h*ψ (a+h) by simp [G,R],show G a = 0 by simp [G,R],sub_zero] at hi
  have hi' := primitive_ftc hu.2.le (show Continuous (fun r => c*ψ r) by fun_prop) hd
  rw [integral_const_mul] at hi'
  have e (r : ℝ) : ramp a h r u * ψ r =
      (Ici u).indicator ψ r - (h:ℂ)⁻¹ * G r := by
    by_cases hr : u ≤ r <;> simp [ramp,G,R,hr] <;> ring
  have ei : Ico a (a+h) ∩ Ici u = Ico u (a+h) := by
    ext r
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu.1.trans h.1,h.2⟩,h.1⟩⟩
  simp_rw [e]
  rw [integral_sub (hI.indicator measurableSet_Ici) (hG'.const_mul _),
    setIntegral_indicator measurableSet_Ici,ei,integral_const_mul]
  have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  linear_combination hi - (h:ℂ) * hi'

end FiniteBorsuk.HeightArc.Smooth
