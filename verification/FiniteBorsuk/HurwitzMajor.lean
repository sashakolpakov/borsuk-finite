module

public import FiniteBorsuk.HurwitzPullback
public import FiniteBorsuk.HurwitzFourier

/-!
# The second-limit estimate from a finite operator bound

The arithmetic hypothesis is wholly finite. Apply the tensor estimate
at precision max(j,q) to a level-j law, and at precision q to the
limiting law. The constants are independent of j and of the marking.
-/

@[expose] public noncomputable section
open MeasureTheory Filter WithLp
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open FiniteBorsuk.MatrixModel.Pivot (uniform source tensorSum tensor_bound integral_source)
open scoped Classical Quaternion RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric digitsMeas observationMeas

variable {s : ℕ} {C : ℝ}

def FiniteBound (T : Finset (Digits s)) (i : Frequency) (C : ℝ) : Prop :=
  ∀ u : ↥T → ℂ, (∑ x : ↥T, ‖∑ y : ↥T, u y * digitWave s i x.val y.val‖ ^ 2) ≤
    C * (frequencies.major 5 i)^2 * ((Fintype.card ↥T : ℝ)^2 * ∑ y, ‖u y‖^2)

def restriction (T : Finset (Digits s)) (i : Frequency) (x y : ↥T) :=
  digitWave s i x.val y.val

theorem tensor_major {T : Finset (Digits s)} [Nonempty ↥T]
    {z : Frequency × Arch} (hc : 0 ≤ C) (hop : FiniteBound T z.1 C)
    (u : ↥T → E → ℂ) (hum : ∀ i, Measurable (u i)) (hub : ∀ i x, ‖u i x‖ ≤ 1) :
    ‖tensorSum annulusLaw (realWave z.2) (restriction T z.1) u u‖ ≤
      frequencies.majorant (realConstant * Real.sqrt C) 5 z := by
  have hdec : 0 ≤ decay z.2 := by unfold decay; positivity
  have hrc := realConstant_pos
  have hma := frequencies.major_nonneg 5 z.1
  have ht := tensor_bound annulusLaw (mul_nonneg hrc.le hdec) zero_le_one
    (fun i j : ↥T => norm_digitWave z.1 i.val j.val)
    (real_bound z.2) (fun a => (one_mul _).trans_le (hop a)) (by positivity)
    u u hum hum hub hub
  rw [one_mul] at ht
  change _ ≤ realConstant * Real.sqrt C * (frequencies.major 5 z.1 * decay z.2)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  apply ht.trans_eq
  rw [mul_pow (realConstant * Real.sqrt C),mul_pow realConstant (Real.sqrt C),Real.sq_sqrt hc]
  ring

def sampleWeight (Q : ProbabilityMeasure (Active s × Bool)) (T : Finset (Digits s))
    (i : ↥T) (x : E) : ℂ := density Q (x,i.val)

lemma sampleWeight_measurable (Q : ProbabilityMeasure (Active s × Bool))
    (T : Finset (Digits s)) (i : ↥T) : Measurable (sampleWeight Q T i) :=
  Complex.continuous_ofReal.measurable.comp
    ((density_measurable Q).comp (measurable_id.prodMk measurable_const))

lemma sampleWeight_bound (Q : ProbabilityMeasure (Active s × Bool)) (T : Finset (Digits s))
    (i : ↥T) (x : E) : ‖sampleWeight Q T i x‖ ≤ 1 := by
  rw [sampleWeight,Complex.norm_real,Real.norm_of_nonneg (density_bounds Q _).1]
  exact (density_bounds Q _).2

def pointLaw := Measure.dirac ()

instance : IsProbabilityMeasure pointLaw := by unfold pointLaw; infer_instance

def unpack (T : Finset (Digits s)) (p : Unit × ↥T × E) := merge T p.2

theorem finite_integration (P : ProbabilityMeasure Marked) {z : Frequency × Arch}
    (h : precision z.1 ≤ s) {T : Finset (Digits s)} [Nonempty ↥T]
    (hp : MeasurePreserving (merge T) ((uniform ↥T).prod annulusLaw)
      ((P.map Prod.fst).map (active s) : Measure (Active s))) :
    pair kernel P z =
      (tensorSum annulusLaw (realWave z.2) (restriction T z.1)
        (sampleWeight (projected P s) T) (sampleWeight (projected P s) T)).re := by
  let Q := projected P s
  let u (_ : Unit) := sampleWeight Q T
  let Φ (_ _ : Unit) := realWave z.2
  let K (_ _ : Unit) := restriction T z.1
  let f (p : (Unit × ↥T × E) × (Unit × ↥T × E)) :=
    observedSignal Q z (unpack T p.1,unpack T p.2)
  have hm : MeasurePreserving (unpack T) (source pointLaw annulusLaw ↥T)
      ((P.map Prod.fst).map (active s) : Measure (Active s)) :=
    hp.comp measurePreserving_snd
  have hf : Measurable f := (measurable_observedSignal Q z).comp
    ((hm.measurable.comp measurable_fst).prodMk (hm.measurable.comp measurable_snd))
  have hb (p) : ‖f p‖ ≤ 1 := norm_observedSignal _ _ _
  have he (a c : Unit) (i j : ↥T) (x y : E) :
      f ((a,i,x),(c,j,y)) = Φ a c x y * u a i x * (u c j y * K a c i j) := by
    simp only [f,Φ,u,K,observedSignal,observedWave,unpack,merge,restriction,sampleWeight]
    ring
  rw [pair_pullback P h hm]
  change (∫ p, f p ∂(source pointLaw annulusLaw ↥T).prod
    (source pointLaw annulusLaw ↥T)).re = _
  rw [integral_source pointLaw annulusLaw u u Φ K f hf hb he]
  simp only [Φ,K,u,integral_const,probReal_univ,one_smul]
  rfl

theorem pair_major (P : ProbabilityMeasure Marked) {z : Frequency × Arch}
    (h : precision z.1 ≤ s) {T : Finset (Digits s)} [Nonempty ↥T]
    (hp : MeasurePreserving (merge T) ((uniform ↥T).prod annulusLaw)
      ((P.map Prod.fst).map (active s) : Measure (Active s)))
    (hc : 0 ≤ C) (hop : FiniteBound T z.1 C) :
    ‖pair kernel P z‖ ≤ frequencies.majorant (realConstant * Real.sqrt C) 5 z := by
  rw [finite_integration P h hp,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (tensor_major (z := z) hc hop
    _ (sampleWeight_measurable _ _) (sampleWeight_bound _ _))

namespace Cylinders

variable (A : Cylinders)

/-- An operator bound on the finite sets occurring in the mesh argument. -/
def UniformBound (C : ℝ) : Prop :=
  ∀ j i, FiniteBound (A.allowed j (max j (precision i))) i C

theorem level_major (hc : 0 ≤ C) (hop : A.UniformBound C)
    (j : ℕ) (P : ProbabilityMeasure Marked) (hp : P.map Prod.fst = A.level j)
    (z : Frequency × Arch) :
    ‖pair kernel P z‖ ≤ frequencies.majorant (realConstant * Real.sqrt C) 5 z := by
  let s := max j (precision z.1)
  let _ : Nonempty ↥(A.allowed j s) := (A.allowed_nonempty j s).to_subtype
  refine pair_major P (le_max_right j (precision z.1)) ?_ hc (hop j z.1)
  rw [hp]
  exact A.active_law (le_max_left _ _)

theorem matches_active {μ : ProbabilityMeasure Ambient} (hm : A.Matches μ) (j : ℕ) :
    μ.map (active j) = (A.level j).map (active j) := by
  have he : μ.map (observe j) = (A.level j).map (observe j) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [hm j,A.level_average le_rfl,A.allowed_self]
  let proj (p : Cube × Digits j) := (unbox p.1,p.2)
  have hp : Measurable proj := ((continuous_unbox.comp continuous_fst).prodMk
    continuous_snd).measurable
  have ha : active j = proj ∘ observe j := rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [ha,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ← Measure.map_map hp (continuous_observe j).measurable,
    ← Measure.map_map hp (continuous_observe j).measurable]
  exact congrArg (fun ν : ProbabilityMeasure (Cube × Digits j) =>
    (ν : Measure (Cube × Digits j)).map proj) he

theorem limit_major {μ : ProbabilityMeasure Ambient} (hm : A.Matches μ)
    (hc : 0 ≤ C) (hop : A.UniformBound C) (P : ProbabilityMeasure Marked)
    (hp : P.map Prod.fst = μ) (z : Frequency × Arch) :
    ‖pair kernel P z‖ ≤ frequencies.majorant (realConstant * Real.sqrt C) 5 z := by
  let j := precision z.1
  let _ : Nonempty ↥(A.allowed j j) := (A.allowed_nonempty j j).to_subtype
  have hh : FiniteBound (A.allowed j j) z.1 C := by
    exact (show max j (precision z.1) = j from max_self _).rec (motive := fun s _ =>
      FiniteBound (A.allowed j s) z.1 C) (hop j z.1)
  refine pair_major P le_rfl ?_ hc hh
  rw [hp,A.matches_active hm]
  exact A.active_law le_rfl

theorem limit_integrable {μ : ProbabilityMeasure Ambient} (hm : A.Matches μ)
    (hc : 0 ≤ C) (hop : A.UniformBound C) (P : ProbabilityMeasure Marked)
    (hp : P.map Prod.fst = μ) : Integrable (pair kernel P) spectral :=
  (frequencies.major_integrable (n := 5) le_rfl (realConstant * Real.sqrt C)).mono'
    (kernel_pair_measurable P).aestronglyMeasurable
    (Eventually.of_forall (A.limit_major hm hc hop P hp))

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
