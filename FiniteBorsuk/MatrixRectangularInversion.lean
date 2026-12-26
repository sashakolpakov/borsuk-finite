module

public import FiniteBorsuk.GroupSlices

/-!
# Inversion on a finite union of residue rectangles

A congruence test on two parameters factors through a finite quotient.
Average the two marks over each rectangle before applying real Fourier
inversion. The only frequency integral left is a finite sum of real
transforms, so there is no need to assume uniform convergence in the
parameter or to interchange an improper integral with a limit.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open FiniteBorsuk.GroupSlices
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Slices

variable {G X I : Type*} [MeasurableSpace G] [MeasurableSpace X]
variable (F : Mark G X) (ρ : Measure G) [IsProbabilityMeasure ρ]

def part (U : Set G) (hU : MeasurableSet U) : Mark G X where
  eval z := if z.1 ∈ U then F.eval z else 0
  measurable := F.measurable.ite (measurable_fst hU) measurable_const
  bounds z := by
    split
    · exact F.bounds z
    · exact ⟨le_rfl,zero_le_one⟩

def avg (x : X) : ℝ := ∫ a, F.eval (a,x) ∂ρ

theorem avg_measurable : Measurable (avg F ρ) :=
  (F.measurable.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable

theorem avg_bounds (x : X) : avg F ρ x ∈ Set.Icc 0 1 := by
  refine ⟨integral_nonneg fun a => (F.bounds _).1, ?_⟩
  have hi : Integrable (fun a => F.eval (a,x)) ρ :=
    Integrable.of_bound (F.measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun a => by
        rw [Real.norm_of_nonneg (F.bounds _).1]
        exact (F.bounds _).2)
  simpa [avg] using integral_mono hi (integrable_const (1:ℝ)) (fun a => (F.bounds _).2)

variable (F' : Mark G X) (ν : Measure (X × X)) [IsFiniteMeasure ν]
  (w : X × X → ℝ)

def term (a : G × G) (p : X × X) :=
  F.eval (a.1,p.1) * F'.eval (a.2,p.2) * w p

theorem term_integrable (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1) :
    Integrable (Function.uncurry (term F F' w)) ((ρ.prod ρ).prod ν) := by
  have hm : Measurable (Function.uncurry (term F F' w)) :=
    ((F.measurable.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (F'.measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))).mul
      (hw.comp measurable_snd)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry, term, norm_mul, Real.norm_of_nonneg (F.bounds _).1,
    Real.norm_of_nonneg (F'.bounds _).1]
  have mul (x y : ℝ) (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x * y ≤ 1 :=
    (mul_le_of_le_one_left hy hx).trans hy'
  exact mul _ _ (mul _ _ (F.bounds _).2 (F'.bounds _).1 (F'.bounds _).2)
    (norm_nonneg _) (hb _)

theorem term_avg (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1) :
    (∫ a, ∫ p, term F F' w a p ∂ν ∂ρ.prod ρ) =
      ∫ p, avg F ρ p.1 * avg F' ρ p.2 * w p ∂ν := by
  rw [integral_integral_swap (term_integrable F ρ F' ν w hw hb)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [term]
  rw [integral_mul_const, integral_prod_mul (fun a => F.eval (a,p.1))
    (fun a => F'.eval (a,p.2))]
  rfl

variable [Fintype I] (r : G → I) (hr : ∀ i, MeasurableSet {x | r x = i})
    (V : I → Set G) (hv : ∀ i, MeasurableSet (V i))

theorem rectangles (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ 1)
    {Z : Set (G × G)} (hz : MeasurableSet Z) (he : ∀ a : G × G, a ∈ Z ↔ a.2 ∈ V (r a.1)) :
    (∫ a in Z, ∫ p, term F F w a p ∂ν ∂ρ.prod ρ) =
      ∑ i, ∫ p, avg (part F _ (hr i)) ρ p.1 * avg (part F _ (hv i)) ρ p.2 * w p ∂ν := by
  simp_rw [← term_avg _ ρ _ ν w hw hb]
  have hi (i : I) : Integrable (fun a =>
      ∫ p, term (part F _ (hr i)) (part F _ (hv i)) w a p ∂ν) (ρ.prod ρ) :=
    (term_integrable (part F _ (hr i)) ρ (part F _ (hv i)) ν w hw hb).integral_prod_left
  rw [← integral_finsetSum _ (fun i _ => hi i), ← integral_indicator hz]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [Finset.sum_eq_single (r a.1)]
  · by_cases ha : a ∈ Z
    · simp [ha,term,part,(he a).mp ha]
    · simp [ha,term,part,mt (he a).mpr ha]
  · intro i _ hi
    simp [term, part, Ne.symm hi]
  · simp

variable {B : Type*} [MeasurableSpace B] {σ : Measure X}
    [IsProbabilityMeasure σ] {κ : Measure (X × X)} [IsProbabilityMeasure κ]
    {τ : Measure B} {W : B → X × X → ℝ} {c : ℝ}

/-- Real Fourier inversion tested against two bounded real marks. -/
def Inversion (σ : Measure X) (κ : Measure (X × X)) (τ : Measure B)
    (W : B → X × X → ℝ) (c : ℝ) : Prop :=
  ∀ f g : X → ℝ, Measurable f → Measurable g →
    (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, g x ∈ Set.Icc 0 1) →
    Integrable (fun β => ∫ p, f p.1 * g p.2 * W β p ∂σ.prod σ) τ ∧
    (∫ β, ∫ p, f p.1 * g p.2 * W β p ∂σ.prod σ ∂τ) =
      c * ∫ p, f p.1 * g p.2 ∂κ

include hr hv in
theorem Inversion.restrict (H : Inversion σ κ τ W c)
    (hw : ∀ β, Measurable (W β)) (hb : ∀ β p, ‖W β p‖ ≤ 1)
    {Z : Set (G × G)} (hz : MeasurableSet Z) (he : ∀ a : G × G, a ∈ Z ↔ a.2 ∈ V (r a.1)) :
    (∫ β, ∫ a in Z, ∫ p, term F F (W β) a p ∂σ.prod σ ∂ρ.prod ρ ∂τ) =
      c * ∫ a in Z, ∫ p, F.eval (a.1,p.1) * F.eval (a.2,p.2) ∂κ ∂ρ.prod ρ := by
  have hu (i : I) := H (avg (part F _ (hr i)) ρ) (avg (part F _ (hv i)) ρ)
    (avg_measurable _ _) (avg_measurable _ _) (avg_bounds _ _) (avg_bounds _ _)
  have hk := rectangles F ρ κ (fun _ => 1) r hr V hv measurable_const
    (fun _ => (norm_one : ‖(1:ℝ)‖ = 1).le) hz he
  simp only [term, mul_one] at hk
  simp_rw [fun β => rectangles F ρ (σ.prod σ) (W β) r hr V hv (hw β) (hb β) hz he]
  rw [hk, integral_finsetSum _ (fun i _ => (hu i).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hu i).2

end FiniteBorsuk.MatrixModel.Slices
