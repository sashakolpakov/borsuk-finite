import FiniteBorsuk.RealRepack
import FiniteBorsuk.RealDecay
import FiniteBorsuk.RealPullback

/-!
# A uniform bound for marked laws at every congruence level

Fix the noise in the two copies of the congruence chart. It only translates
the arguments of the character, and the character estimate is uniform
in both translations. Separately, fixing the arithmetic variables leaves
ordinary Fourier decay for two measurable densities on the shell.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas integralBorel

local instance finite_angular : SFinite angularLaw := by
  unfold angularLaw
  infer_instance

def markWeight (P : ProbabilityMeasure (Ambient × Bool)) (x : Ambient) : ℂ := density P x

theorem markWeight_measurable (P : ProbabilityMeasure (Ambient × Bool)) :
    Measurable (markWeight P) :=
  Complex.continuous_ofReal.measurable.comp (density_measurable P)

theorem markWeight_norm (P : ProbabilityMeasure (Ambient × Bool)) (x : Ambient) :
    ‖markWeight P x‖ ≤ 1 := by
  rw [markWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_bounds P x).1]
  exact (density_bounds P x).2

variable (A : System 9) [MeasurableSpace A.Params] [BorelSpace A.Params]

abbrev LiftDomain := (A.Params × IntegralSpace) × S × ℝ

def withNoise (d : ℕ) (x : A.LiftDomain) : Ambient :=
  ((A.chartPoint (x.1.1,x.2)).1, A.chartVector x.1.1 + (d : IntegralSpace) * x.1.2)

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem noise_continuous (d : ℕ) : Continuous (A.withNoise d) :=
  (A.continuous_chartPoint.comp (continuous_fst.fst.prodMk continuous_snd)).fst.prodMk
    ((A.continuous_chartVector.comp continuous_fst.fst).add
      (continuous_const.mul continuous_fst.snd))

def noiseLaw : Measure A.LiftDomain := (A.law.prod uniformIntegral).prod angularLaw

instance : IsProbabilityMeasure A.noiseLaw := by unfold noiseLaw; infer_instance

theorem withNoise_law (ν : ProbabilityMeasure Ambient)
    (hν : ν = A.target (radii 8) ∨ ∃ j, ν = A.level (radii 8) j) :
    ∃ d : ℕ, MeasurePreserving (A.withNoise d) A.noiseLaw (ν : Measure Ambient) := by
  rcases hν with rfl | ⟨j,rfl⟩
  · have he : A.withNoise 0 = A.chartPoint ∘ Prod.map Prod.fst id := by
      funext x
      simp only [withNoise, Nat.cast_zero, zero_mul, add_zero]
      rfl
    refine ⟨0, ?_⟩
    rw [he]
    exact (A.chart_preserving (radii 8)).comp
      ((measurePreserving_fst (μ := A.law) (ν := uniformIntegral)).prod
        (MeasurePreserving.id angularLaw))
  · have hl : MeasurePreserving (A.liftPoint j) ((A.polarLaw (radii 8)).prod uniformIntegral)
        (A.level (radii 8) j : Measure Ambient) :=
      ⟨(A.continuous_liftPoint _).measurable, rfl⟩
    exact ⟨modulus j, hl.comp (swap_last A.law uniformIntegral angularLaw)⟩

def oscillation (P : ProbabilityMeasure (Ambient × Bool)) (d : ℕ) (z : Param) : ℂ :=
  ∫ p, signal P z (A.withNoise d p.1) (A.withNoise d p.2) ∂A.noiseLaw.prod A.noiseLaw

def realControl (C : ℝ) : Prop :=
  ∀ (t : ℝ) (f g : S × ℝ → ℂ), Measurable f → Measurable g →
      (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
        f x * g y ∂angularLaw ∂angularLaw‖ ≤ C * (1 + ‖t‖)^(-(9:ℝ)/2)

/-- A phase constant on a fiber leaves its oscillatory integral
unchanged in norm. -/
private theorem phase_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F H : X → X → ℂ) (e : ℂ) (he : ‖e‖ = 1) {B : ℝ}
    (h : ‖∫ y, ∫ x, H x y ∂μ ∂μ‖ ≤ B)
    (hF : ∀ x y, F x y = e * H x y) :
    ‖∫ y, ∫ x, F x y ∂μ ∂μ‖ ≤ B := by
  simp_rw [hF, integral_const_mul]
  rw [norm_mul, he, one_mul]
  exact h

private theorem phase_left (e z u v : ℂ) :
    e * z * u * v = e * (z * u * v) := by simp only [mul_assoc]

private theorem phase_right (e z u v : ℂ) :
    z * e * u * v = e * (z * u * v) := by rw [mul_comm z e, phase_left]

private theorem measured_pair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Y → Y → ℂ) (hf : Measurable (Function.uncurry f))
    (v : X → Y) (hv : Measurable v) :
    Measurable (fun p : X × X => f (v p.1) (v p.2)) :=
  hf.comp ((hv.comp measurable_fst).prodMk (hv.comp measurable_snd))

private theorem measured_signal {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X → Ambient)
    (hv : Measurable v) :
    Measurable (fun p : X × X => signal P z (v p.1) (v p.2)) :=
  measured_pair (signal P z) (signal_measurable P z) v hv

private theorem split_signal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X × Y → Ambient)
    (hv : Measurable v) (B : ℝ)
    (h : ∀ b c, ‖∫ y, ∫ x, signal P z (v (b,x)) (v (c,y)) ∂ν ∂ν‖ ≤ B) :
    ‖∫ p, signal P z (v p.1) (v p.2) ∂(μ.prod ν).prod (μ.prod ν)‖ ≤ B :=
  split_bound μ ν (fun p => signal P z (v p.1) (v p.2)) (measured_signal P z v hv)
    (fun p => signal_bound P z (v p.1) (v p.2)) B (fun p => h p.1 p.2)

private theorem reverse_signal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : Y → X} (hr : MeasurePreserving r ν μ)
    (P : ProbabilityMeasure (Ambient × Bool)) (z : Param) (v : X → Ambient)
    (hv : Measurable v) :
    (∫ p, signal P z (v p.1) (v p.2) ∂μ.prod μ) =
      ∫ p, signal P z (v (r p.1)) (v (r p.2)) ∂ν.prod ν :=
  (integro_swap (hr.prod hr) (measured_signal P z v hv)).symm

private theorem mark_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure (Ambient × Bool)) (v : X × Y → Ambient)
    (hv : Measurable v) (b : X) : Measurable (fun x => markWeight P (v (b,x))) :=
  (markWeight_measurable P).comp (hv.comp (measurable_const.prodMk measurable_id))

theorem shell_control (P : ProbabilityMeasure (Ambient × Bool)) (d : ℕ) (z : Param)
    {C : ℝ} (hc : realControl C) :
    ‖A.oscillation P d z‖ ≤ C * (1 + ‖z.2‖)^(-(9:ℝ)/2) := by
  have hm := (A.noise_continuous d).measurable
  refine split_signal (A.law.prod uniformIntegral) angularLaw P z (A.withNoise d) hm
    (C * (1 + ‖z.2‖)^(-(9:ℝ)/2)) ?_
  intro b c
  let u (b : A.Params × IntegralSpace) := A.chartVector b.1 + (d : IntegralSpace) * b.2
  let w (b : A.Params × IntegralSpace) (x : S × ℝ) := markWeight P (A.withNoise d (b,x))
  have hw (a : A.Params × IntegralSpace) : Measurable (w a) :=
    mark_measurable P (A.withNoise d) hm a
  have h := hc z.2 (w b) (w c) (hw b) (hw c)
    (fun x => markWeight_norm P (A.withNoise d (b,x))) (fun y => markWeight_norm P (A.withNoise d (c,y)))
  refine phase_bound angularLaw
    (fun x y => signal P z (A.withNoise d (b,x)) (A.withNoise d (c,y)))
    (fun x y => Complex.exp (2 * Real.pi * Complex.I * z.2 * (pointOf x ⬝ᵥ pointOf y : ℝ)) *
      w b x * w c y) (z.1.val (u b ⬝ᵥ u c)) (frequency_norm _ _) h ?_
  intro x y
  exact phase_left _ _ (w b x) (w c y)

abbrev ReverseDomain := (IntegralSpace × S × ℝ) × A.Params

def reverseSample (p : A.ReverseDomain) : A.LiftDomain := ((p.2,p.1.1),p.1.2)

theorem reverse_preserving : MeasurePreserving A.reverseSample
    ((uniformIntegral.prod angularLaw).prod A.law) A.noiseLaw := by
  have hs : MeasurePreserving Prod.swap (uniformIntegral.prod A.law)
      (A.law.prod uniformIntegral) := Measure.measurePreserving_swap
  exact (hs.prod (MeasurePreserving.id angularLaw)).comp (swap_last uniformIntegral angularLaw A.law)

theorem residue_control (P : ProbabilityMeasure (Ambient × Bool)) (d : ℕ) (z : Param) :
    ‖A.oscillation P d z‖ ≤ Real.sqrt ((4 / (denominator z.1 : ℝ)) ^ 7) := by
  have hm := (A.noise_continuous d).measurable
  have hp := A.reverse_preserving
  let v := A.withNoise d ∘ A.reverseSample
  have hv : Measurable v := hm.comp hp.measurable
  unfold oscillation
  rw [reverse_signal hp P z (A.withNoise d) hm]
  refine split_signal (uniformIntegral.prod angularLaw) A.law P z v hv
    (Real.sqrt ((4 / (denominator z.1 : ℝ)) ^ 7)) ?_
  intro b c
  let u (b : IntegralSpace × S × ℝ) := (d : IntegralSpace) * b.1
  let w (b : IntegralSpace × S × ℝ) (x : A.Params) := markWeight P (v (b,x))
  have hw (a : IntegralSpace × S × ℝ) : Measurable (w a) :=
    mark_measurable P v hv a
  have h := A.arithmetic_decay_shift z.1 (A.annihilator_measurable z.1) (u b) (u c)
    (w b) (w c) (hw b) (hw c) (fun x => markWeight_norm P (v (b,x))) (fun y => markWeight_norm P (v (c,y)))
  let e := Complex.exp (2 * Real.pi * Complex.I * z.2 * (pointOf b.2 ⬝ᵥ pointOf c.2 : ℝ))
  have he : ‖e‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  refine phase_bound A.law
    (fun x y => signal P z (v (b,x)) (v (c,y)))
    (fun x y => z.1.val ((A.chartVector x + u b) ⬝ᵥ (A.chartVector y + u c)) *
      w b x * w c y) e he (h.trans (Real.sqrt_le_sqrt (A.annihilator_mass z.1))) ?_
  intro x y
  exact phase_right e _ (w b x) (w c y)

theorem major_proved : A.Major := by
  obtain ⟨C,hC,h⟩ := real_decay
  refine ⟨scale^2 * (4^7 * C)^((1:ℝ)/3), ?_⟩
  intro ν hν P hP
  obtain ⟨d,hd⟩ := A.withNoise_law ν hν
  have hp : MeasurePreserving (A.withNoise d) A.noiseLaw (P.map Prod.fst : Measure Ambient) :=
    hP.symm ▸ hd
  filter_upwards with z
  rw [pair_pullback P z hp, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have he := mixed_estimate hC (norm_nonneg _) z (A.residue_control P d z)
    (A.shell_control P d z h)
  rw [mixedBound, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans he) (sq_nonneg _)

end FiniteBorsuk.RealTransfer.System
