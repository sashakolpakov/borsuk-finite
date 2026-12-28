module

public import FiniteBorsuk.HurwitzProjection

/-!
# Pulling the observed quaternionic phases back to a product space

No independence assumption on the marks is needed. The density of
the selected law after projection is still between zero and one.
-/

@[expose] public noncomputable section
open MeasureTheory Filter WithLp
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric digitsMeas

local instance activeBorel (s : ℕ) : BorelSpace (Active s) := inferInstance
local instance activeCountable (s : ℕ) : SecondCountableTopology (Active s) := inferInstance

variable {s : ℕ}

def digitWave (s : ℕ) (i : Frequency) (x y : Digits s) :=
  phase (Arc.α i) (Chart.form (integralTuple (lift s x)) (integralTuple (lift s y)))

def observedWave (s : ℕ) (z : Frequency × Arch) (p : Active s × Active s) :=
  digitWave s z.1 p.1.2 p.2.2 * realWave z.2 p.1.1 p.2.1

lemma norm_phase (a b : ℍ) : ‖phase a b‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma norm_digitWave (i : Frequency) (x y : Digits s) : ‖digitWave s i x y‖ = 1 := norm_phase _ _

lemma norm_observedWave (z : Frequency × Arch) (p : Active s × Active s) :
    ‖observedWave s z p‖ = 1 := by
  rw [observedWave,norm_mul,norm_digitWave,realWave,norm_phase,mul_one]

lemma continuous_block (i : Fin 5) : Continuous (fun x => block x i) := by
  refine Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_)
  exact continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)

lemma continuous_observedWave (s : ℕ) (z : Frequency × Arch) :
    Continuous (observedWave s z) := by
  have hd : Continuous (fun p : Digits s × Digits s => digitWave s z.1 p.1 p.2) :=
    continuous_of_discreteTopology
  refine (hd.comp (continuous_fst.snd.prodMk continuous_snd.snd)).mul ?_
  have hform : Continuous (fun p : Active s × Active s =>
      Chart.form (block p.1.1) (block p.2.1)) :=
    continuous_finsetSum _ fun k _ => ((continuous_block k).comp continuous_fst.fst).star.mul
      ((continuous_block k).comp continuous_snd.fst)
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner hform)))

lemma compatible_lift {i : Frequency} (h : precision i ≤ s) (p : Ambient) :
    record (precision i) (lift (precision i) (digits (precision i) p.2)) =
      record (precision i) (lift s (digits s p.2)) := by
  rw [record_lift]
  exact digits_nested h (record_lift s (digits s p.2)).symm

lemma kernel_observed {z : Frequency × Arch} (h : precision z.1 ≤ s) (x y : Marked) :
    kernel z (x,y) =
      if x.2 = true ∧ y.2 = true then (observedWave s z (active s x.1,active s y.1)).re
      else 0 := by
  change entry z x y = _
  rw [entry,finiteTuple,finiteTuple,phase_congruent z.1 (compatible_lift h x.1)
    (compatible_lift h y.1)]
  rfl

lemma selected_density {Y : Type*} [MeasurableSpace Y]
    (P : ProbabilityMeasure (Y × Bool)) :
    (P.map Prod.fst : Measure Y).withDensity
      (fun y => ENNReal.ofReal (density P y)) = Transfer.selected P := by
  refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le (selected_le P)))
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le (selected_le P)] with y hy
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ (1 : ENNReal) from hy)
  rw [ENNReal.toReal_one] at hb
  rw [density,min_eq_left hb,ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hy

def observedSignal (Q : ProbabilityMeasure (Active s × Bool)) (z : Frequency × Arch)
    (p : Active s × Active s) :=
  observedWave s z p * density Q p.1 * density Q p.2

lemma measurable_observedSignal (Q : ProbabilityMeasure (Active s × Bool))
    (z : Frequency × Arch) : Measurable (observedSignal Q z) := by
  have h := Complex.continuous_ofReal.measurable.comp (density_measurable Q)
  exact ((continuous_observedWave s z).measurable.mul (h.comp measurable_fst)).mul
    (h.comp measurable_snd)

lemma norm_observedSignal (Q : ProbabilityMeasure (Active s × Bool)) (z : Frequency × Arch)
    (p : Active s × Active s) : ‖observedSignal Q z p‖ ≤ 1 := by
  rw [observedSignal,norm_mul,norm_mul,norm_observedWave,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (density_bounds Q _).1,
    Real.norm_of_nonneg (density_bounds Q _).1]
  exact (mul_le_of_le_one_right (density_bounds Q _).1 (density_bounds Q _).2).trans
    (density_bounds Q _).2

lemma integral_observedSignal (Q : ProbabilityMeasure (Active s × Bool)) (z : Frequency × Arch) :
    (∫ p, observedWave s z p ∂(Transfer.selected Q).prod (Transfer.selected Q)) =
      ∫ p, observedSignal Q z p ∂(Q.map Prod.fst : Measure (Active s)).prod
        (Q.map Prod.fst : Measure (Active s)) := by
  let f (x : Active s) := ENNReal.ofReal (density Q x)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (density_measurable Q)
  have hm : Measurable (fun p : Active s × Active s => f p.1 * f p.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [← selected_density Q,prod_withDensity hf hf,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [f,ENNReal.toReal_mul,ENNReal.toReal_ofReal (density_bounds Q _).1,
    Complex.real_smul,Complex.ofReal_mul,observedSignal]
  ring

theorem pair_project (P : ProbabilityMeasure Marked) {z : Frequency × Arch}
    (h : precision z.1 ≤ s) : pair kernel P z =
      (∫ p, observedWave s z p ∂(Transfer.selected (projected P s)).prod
        (Transfer.selected (projected P s))).re := by
  let B := {a : Marked | a.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have hp : MeasurePreserving Prod.fst ((P : Measure Marked).restrict B)
      (Transfer.selected P) := ⟨measurable_fst,rfl⟩
  have ho := (projected_selected (s := s) P).comp hp
  have hpp := ho.prod ho
  rw [Measure.prod_restrict] at hpp
  have hi : Integrable (observedWave s z) ((Transfer.selected (projected P s)).prod
      (Transfer.selected (projected P s))) :=
    Integrable.of_bound (continuous_observedWave s z).aestronglyMeasurable 1
      (Eventually.of_forall fun p => (norm_observedWave z p).le)
  have hm : Measurable (fun p => (observedWave s z p).re) :=
    Complex.continuous_re.measurable.comp (continuous_observedWave s z).measurable
  have hr : (∫ p, (observedWave s z p).re ∂(Transfer.selected (projected P s)).prod
      (Transfer.selected (projected P s))) =
      (∫ p, observedWave s z p ∂(Transfer.selected (projected P s)).prod
        (Transfer.selected (projected P s))).re := integral_re hi
  rw [← hr,← hpp.map_eq,
    integral_map hpp.measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator (hb.prod hb)]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change kernel z (p.1,p.2) = _
  rw [kernel_observed h]
  simp only [Set.indicator_apply,Set.mem_prod,B,Set.mem_ofPred_eq]
  rfl

theorem pair_pullback (P : ProbabilityMeasure Marked) {z : Frequency × Arch}
    (h : precision z.1 ≤ s) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {π : X → Active s}
    (hp : MeasurePreserving π μ ((P.map Prod.fst).map (active s) : Measure (Active s))) :
    pair kernel P z =
      (∫ p, observedSignal (projected P s) z (π p.1,π p.2) ∂μ.prod μ).re := by
  rw [← projected_marginal P] at hp
  have hh := hp.prod hp
  rw [pair_project P h,integral_observedSignal,← hh.map_eq,
    integral_map hh.measurable.aemeasurable
      (measurable_observedSignal _ _).aestronglyMeasurable]
  rfl

end FiniteBorsuk.Hurwitz.Lattice
