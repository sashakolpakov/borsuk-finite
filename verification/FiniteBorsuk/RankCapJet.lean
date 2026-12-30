module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Second coefficients of integrated polynomials

We compare the t² coefficients along each direction by a symmetric
difference. Continuity on a compact set suffices to justify the limit.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace FiniteBorsuk.RankCap

def QuadLim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun t => (f t + f (-t) - 2*f 0) / (2*t^2)) (𝓝[≠] 0) (𝓝 a)

theorem QuadLim.sub {f g : ℝ → ℝ} {a b : ℝ} (h : QuadLim f a) (k : QuadLim g b) :
    QuadLim (fun t => f t - g t) (a-b) := by
  unfold QuadLim at *
  refine (h.sub k).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  ring

theorem QuadLim.mul {f : ℝ → ℝ} {a : ℝ} (h : QuadLim f a) (c : ℝ) :
    QuadLim (fun t => c * f t) (c*a) := by
  unfold QuadLim at *
  refine (h.const_mul c).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  ring

theorem QuadLim.unique {f g : ℝ → ℝ} {a b : ℝ} (h : QuadLim f a)
    (k : QuadLim g b) (he : ∀ t, f t = g t) : a = b := by
  rw [funext he] at h
  exact tendsto_nhds_unique h k

variable {X : Type} [TopologicalSpace X] {f g : ℝ → X → ℝ}
  {a b c d e u : X → ℝ}

/-- An exact quadratic expansion with continuous third remainder. -/
structure Jet (f : ℝ → X → ℝ) (a b c : X → ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  ex : ∃ r : ℝ → X → ℝ, Continuous r.uncurry ∧
    ∀ t x, f t x = a x + t*b x + t^2*c x + t^3*r t x

theorem Jet.pure (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (he : ∀ t x, f t x = a x + t*b x + t^2*c x) : Jet f a b c :=
  ⟨ha,hb,hc,fun _ _ => 0,by unfold Function.uncurry; fun_prop,fun t x => by simp [he]⟩

theorem Jet.mul (hf : Jet f a b c) (hg : Jet g d e u) :
    Jet (fun t x => f t x * g t x) (fun x => a x * d x) (fun x => a x*e x + b x*d x)
      (fun x => a x*u x + b x*e x + c x*d x) := by
  obtain ⟨ha,hb,hc,r,hr,hf'⟩ := hf
  obtain ⟨hd,he,hu,s,hs,hg'⟩ := hg
  refine ⟨by fun_prop,by fun_prop,by fun_prop,
    fun t x => b x * u x + c x * (e x + t*u x) +
      r t x * (d x + t*e x + t^2*u x) +
      (a x + t*b x + t^2*c x + t^3*r t x) * s t x, ?_, ?_⟩
  · unfold Function.uncurry at *
    fun_prop
  · intro t x
    rw [hf',hg']; ring

theorem Jet.pow (hf : Jet f a b c) (n : ℕ) :
    Jet (fun t x => (f t x)^(n+2)) (fun x => a x^(n+2))
      (fun x => (n+2:ℝ) * a x^(n+1) * b x)
      (fun x => (n+2:ℝ)*a x^(n+1)*c x + ((n+2:ℝ)*(n+1:ℝ)/2)*a x^n*b x^2) := by
  induction n with
  | zero =>
    convert hf.mul hf using 1
    · funext t x; ring
    · funext x; ring
    · funext x; push_cast; ring
    · funext x; push_cast; ring
  | succ n ih =>
    convert ih.mul hf using 1
    · funext t x; rw [show n.succ + 2 = n+2+1 by omega,pow_succ]
    · funext x; rw [show n.succ + 2 = n+2+1 by omega,pow_succ]
    · funext x; push_cast; ring
    · funext x; push_cast; ring

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]

theorem Jet.integral (hf : Jet f a b c) (μ : Measure X) [IsFiniteMeasure μ] :
    QuadLim (fun t => ∫ x, f t x ∂μ) (∫ x, c x ∂μ) := by
  obtain ⟨ha,hb,hc,r,hr,he⟩ := hf
  have hr' : Continuous (fun t => ∫ x, r t x ∂μ) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support (μ:=μ) (f:=r)
      isCompact_univ hr.continuousOn (by simp)
  have eq (t : ℝ) : (∫ x, f t x ∂μ) =
      (∫ x, a x ∂μ) + t*(∫ x, b x ∂μ) + t^2*(∫ x, c x ∂μ) + t^3*(∫ x, r t x ∂μ) := by
    have hr₀ : Continuous (r t) := hr.comp (continuous_const.prodMk continuous_id)
    simp_rw [he]
    rw [integral_add,integral_add,integral_add,integral_const_mul,integral_const_mul,
      integral_const_mul]
    all_goals
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
  have hl : Continuous (fun t : ℝ => (∫ x, c x ∂μ) +
      t*((∫ x, r t x ∂μ) - ∫ x, r (-t) x ∂μ)/2) :=
    continuous_const.add ((continuous_id.mul
      (hr'.sub (hr'.comp continuous_neg))).div_const _)
  have ht := hl.continuousAt (x:=(0:ℝ))
  rw [ContinuousAt] at ht
  simp only [zero_mul,zero_div,add_zero] at ht
  unfold QuadLim
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [eq,eq,eq]
  field_simp; ring

end FiniteBorsuk.RankCap
