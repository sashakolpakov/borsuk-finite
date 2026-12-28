import FiniteBorsuk.RealLists
import FiniteBorsuk.RealFormula
import FiniteBorsuk.RealLevels
import FiniteBorsuk.RealRadii

/-!
# The polar chart and its finite-precision lifts

The full law is the pushforward of Haar measure on the parameter
group, angular probability on the sphere and a radial law. For the
level-j law add an independent Haar vector times the modulus. This
allows arbitrary higher digits while preserving all chart congruences
at the specified level.
-/

open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.RealCap
open scoped Classical
noncomputable section
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact ambientMetric ambientMeas

abbrev IntegralSpace := Fin 9 → ScalarRing
abbrev integralBorel : MeasurableSpace IntegralSpace := borel _
attribute [local instance] integralBorel
instance : BorelSpace IntegralSpace := ⟨rfl⟩

def uniformIntegral : Measure IntegralSpace :=
  Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure uniformIntegral where
  measure_univ := by unfold uniformIntegral; exact Measure.addHaarMeasure_self

variable (A : System 9)

def chartVector (b : A.Params) : IntegralSpace :=
  fun i p => (A p).plane.chart (b p) i

theorem continuous_chartVector : Continuous A.chartVector := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  have hc : Continuous (fun b : A.Params => (b p).val) :=
    continuous_subtype_val.comp (continuous_apply p)
  change Continuous (fun b : A.Params => (A p).plane.chart (b p) i)
  simp only [Plane.chart, Plane.assemble, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hd := hc.dotProduct hc
  have hi := (continuous_apply i).comp hc
  simp only [Function.comp_def] at hi
  exact (continuous_const.add (continuous_const.mul hi)).add
    ((continuous_const.mul hd).mul continuous_const)

abbrev Domain := A.Params × S × ℝ

def chartPoint (x : A.Domain) : Ambient :=
  (fun i => Set.projIcc (-1) 1 (by norm_num) (x.2.2 * (x.2.1.val i)), A.chartVector x.1)

theorem continuous_chartPoint : Continuous A.chartPoint := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (A.continuous_chartVector.comp continuous_fst)
  refine continuous_projIcc.comp (Continuous.mul continuous_snd.snd ?_)
  exact (PiLp.continuous_apply 2 _ i).comp
    (continuous_subtype_val.comp continuous_snd.fst)

def liftPoint (j : ℕ) (x : A.Domain × IntegralSpace) : Ambient :=
  ((A.chartPoint x.1).1, (A.chartPoint x.1).2 + (modulus j : IntegralSpace) * x.2)

theorem continuous_liftPoint (j : ℕ) : Continuous (A.liftPoint j) :=
  (A.continuous_chartPoint.comp continuous_fst).fst.prodMk
    ((A.continuous_chartPoint.comp continuous_fst).snd.add (continuous_const.mul continuous_snd))

variable [MeasurableSpace A.Params] [BorelSpace A.Params] (ρ : ProbabilityMeasure ℝ)

instance polar_probability : IsProbabilityMeasure (A.polarLaw ρ) := by
  unfold polarLaw
  infer_instance

def target : ProbabilityMeasure Ambient :=
  ⟨(A.polarLaw ρ).map A.chartPoint, (Measure.isProbabilityMeasure_map_iff
    A.continuous_chartPoint.measurable.aemeasurable).mpr inferInstance⟩

theorem chart_preserving :
    MeasurePreserving A.chartPoint (A.polarLaw ρ) (A.target ρ : Measure Ambient) :=
  ⟨A.continuous_chartPoint.measurable, rfl⟩

def level (j : ℕ) : ProbabilityMeasure Ambient :=
  ⟨((A.polarLaw ρ).prod uniformIntegral).map (A.liftPoint j),
   (Measure.isProbabilityMeasure_map_iff (A.continuous_liftPoint j).measurable.aemeasurable).mpr
     inferInstance⟩



attribute [local instance] residueTopology residueDiscrete digitsMetric

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem observe_lift (j : ℕ) (x : A.Domain × IntegralSpace) :
    observe j (A.liftPoint j x) = observe j (A.chartPoint x.1) := by
  refine Prod.ext rfl ?_
  funext i p
  have hdiv : p.val.val^j ∣ modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  simp only [observe, liftPoint, digits, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, map_add,
    map_mul, map_natCast, hz, zero_mul, add_zero]

theorem observe_law (j : ℕ) :
    (A.level ρ j).map (observe j) = (A.target ρ).map (observe j) := by
  apply Subtype.ext
  have hm : Measurable (observe (D := Cube) j) := (continuous_observe _).measurable
  change (((A.polarLaw ρ).prod uniformIntegral).map (A.liftPoint j)).map (observe j) =
    ((A.polarLaw ρ).map A.chartPoint).map (observe j)
  rw [Measure.map_map hm (A.continuous_liftPoint j).measurable,
    Measure.map_map hm A.continuous_chartPoint.measurable]
  have he : observe j ∘ A.liftPoint j = (observe j ∘ A.chartPoint) ∘ Prod.fst :=
    funext (A.observe_lift j)
  rw [he, ← Measure.map_map (hm.comp A.continuous_chartPoint.measurable) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem congruence_limit : Tendsto (A.level ρ) atTop (𝓝 (A.target ρ)) :=
  tendsto_of_matching_digits (D := Cube) (Eventually.of_forall (A.observe_law ρ))

end FiniteBorsuk.RealTransfer.System
