module

public import FiniteBorsuk.RealSharpEstimates

/-!
# The marked kernel for the real lattice model

Its two factors see the same integral dot product at a sample point.
The profinite coordinate contributes the rational center, and the
rescaled real coordinate contributes the displacement from that center.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric

/-- A p-adic residue is locally constant, also at level zero. -/
private theorem residue_continuous {p : ℕ} [Fact p.Prime] (j : ℕ)
    (f : ZMod (p ^ j) → ℂ) :
    Continuous (fun x : ℤ_[p] => f (PadicInt.toZModPow j x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (continuousAt_const (y := f (PadicInt.toZModPow j x))).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ) ^ (-(j : ℤ)) by positivity)]
    with y hy
  have h : PadicInt.toZModPow j y = PadicInt.toZModPow j x := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hy).le
  exact congrArg f h

theorem frequency_continuous (χ : GlobalFrequency) : Continuous χ.val := by
  obtain ⟨j, a, ha⟩ := χ.prop
  rw [← ha]
  unfold evaluateFrequency phase
  apply continuous_finsetProd
  intro p _
  exact (residue_continuous j (fun r => ZMod.stdAddChar (a p * r))).comp
    (continuous_apply p.val)

variable {Y : Type*} [MetricSpace Y]
  (c : ℝ) (y : Y → Fin d → ℝ) (η : Y → Fin d → ScalarRing)
  (hy : Continuous y) (hη : Continuous η)

/-- The marks select the two endpoints simultaneously. -/
def entry (z : Param) (u v : Y × Bool) : ℝ :=
  if u.2 = true ∧ v.2 = true then
    c^2 * (z.1.val (η u.1 ⬝ᵥ η v.1) *
      Complex.exp (2 * Real.pi * Complex.I * z.2 * (y u.1 ⬝ᵥ y v.1 : ℝ))).re
  else 0

include hy hη in
theorem entry_continuous {X : Type*} [TopologicalSpace X] (χ : GlobalFrequency)
    {t : X → ℝ} {u v : X → Y × Bool}
    (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => entry c y η (χ, t x) (u x) (v x)) := by
  let marked (b : Bool × Bool) : ℝ := if b.1 = true ∧ b.2 = true then 1 else 0
  have hm : Continuous (fun x => marked ((u x).2, (v x).2)) :=
    (continuous_of_discreteTopology (f := marked)).comp (hu.snd.prodMk hv.snd)
  have hy' := (hy.comp hu.fst).dotProduct (hy.comp hv.fst)
  have hη' := (hη.comp hu.fst).dotProduct (hη.comp hv.fst)
  have he : Continuous (fun x => Complex.exp (2 * Real.pi * Complex.I * t x *
      (y (u x).1 ⬝ᵥ y (v x).1 : ℝ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp ht)).mul (Complex.continuous_ofReal.comp hy'))
  have h := hm.mul ((continuous_const (y := c ^ 2)).mul (Complex.continuous_re.comp
    (((frequency_continuous χ).comp hη').mul he)))
  apply h.congr
  intro x
  simp only [entry, marked, Pi.mul_apply, Function.comp_apply, ite_mul, one_mul, zero_mul]

variable [CompactSpace Y]

/-- The real transfer kernel as a bounded continuous function of two marked points. -/
def kernel : Kernels Y := fun z =>
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a => entry c y η z a.1 a.2,
      entry_continuous c y η hy hη z.1 continuous_const continuous_fst continuous_snd⟩

theorem kernel_apply (z : Param) (u v : Y × Bool) :
    kernel c y η hy hη z (u, v) = entry c y η z u v := rfl

theorem kernel_joint_continuous (χ : GlobalFrequency) :
    Continuous (fun a : ℝ × ((Y × Bool) × (Y × Bool)) =>
      kernel c y η hy hη (χ, a.1) a.2) :=
  entry_continuous c y η hy hη χ continuous_fst continuous_snd.fst continuous_snd.snd

theorem kernel_measurable (a : (Y × Bool) × (Y × Bool)) :
    Measurable (fun z => kernel c y η hy hη z a) := by
  apply measurable_from_prod_countable_right
  intro χ
  exact ((kernel_joint_continuous c y η hy hη χ).comp
    (continuous_id.prodMk (continuous_const (y := a)))).measurable

theorem kernel_pair_measurable [MeasurableSpace Y] [BorelSpace Y]
    (P : ProbabilityMeasure (Y × Bool)) :
    Measurable (pair (X := Y × Bool) (T := Param) (kernel c y η hy hη) P) := by
  apply measurable_from_prod_countable_right
  intro χ
  let f (t : ℝ) (a : (Y × Bool) × (Y × Bool)) := kernel c y η hy hη (χ, t) a
  have hf : StronglyMeasurable (Function.uncurry f) :=
    (kernel_joint_continuous c y η hy hη χ).stronglyMeasurable
  exact (hf.integral_prod_right (ν := (P.prod P : Measure ((Y × Bool) × (Y × Bool))))).measurable

/-- The two coordinate maps on an integer grid give precisely the entry
used in the finite phase calculation of `Boxes`. -/
theorem kernel_entries {ι : Type*} {S : Finset ℤ} (N : ℕ)
    (p : ι → Y) (grid : ι → Fin d → S)
    (hygrid : ∀ i l, y (p i) l = ((grid i l : ℤ) : ℝ) / N)
    (hηgrid : ∀ i l, η (p i) l = ((grid i l : ℤ) : ScalarRing))
    (z : Param) (i k : ι) (b b' : Bool) :
    kernel c y η hy hη z ((p i, b), (p k, b')) =
      if b = true ∧ b' = true then
        c^2 * (Sampling.phase (position N z) (grid i) (grid k)).re else 0 := by
  let d : ℤ := ∑ l, (grid i l : ℤ) * (grid k l : ℤ)
  have hη' : η (p i) ⬝ᵥ η (p k) = (d : ScalarRing) := by
    simp only [dotProduct, hηgrid, d, Int.cast_sum, Int.cast_mul]
  have hy' : y (p i) ⬝ᵥ y (p k) = (d : ℝ) / (N : ℝ)^2 := by
    simp only [dotProduct, hygrid, div_mul_div_comm, ← Finset.sum_div, d,
      Int.cast_sum, Int.cast_mul, sq]
  have he :
      z.1.val (η (p i) ⬝ᵥ η (p k)) *
        Complex.exp (2 * Real.pi * Complex.I * z.2 * (y (p i) ⬝ᵥ y (p k) : ℝ)) =
      Sampling.phase (position N z) (grid i) (grid k) := by
    rw [hη', hy', integral_argument, ← Complex.exp_add, Sampling.phase, position, RealTransfer.Arc.point]
    change Complex.exp _ = Complex.exp (_ * (d : ℂ))
    congr 1
    push_cast
    ring
  simp only [kernel_apply, entry, he]

end FiniteBorsuk.RealSharp.System
