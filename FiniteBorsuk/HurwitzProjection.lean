module

public import FiniteBorsuk.HurwitzRotation
public import FiniteBorsuk.HurwitzDistribution
public import FiniteBorsuk.MatrixMajor

/-!
# Projecting the limiting measures onto the active coordinates

Each rational frequency uses finitely many digits. At any finer
precision the joint law needed for that character is an explicit
product of the normalized Euclidean annulus and the finite uniform
law. Projecting the marks retains arbitrary dependence on these data.
-/

@[expose] public noncomputable section
open MeasureTheory Filter WithLp
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open FiniteBorsuk.MatrixModel.Pivot (uniform source)
open scoped Classical Quaternion RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric observationMeas

abbrev digitsMeas (s : ℕ) : MeasurableSpace (Digits s) := borel (Digits s)
attribute [local instance] digitsMeas
instance digitsBorel (s : ℕ) : BorelSpace (Digits s) := ⟨rfl⟩

abbrev Active (s : ℕ) := E × Digits s

def unbox (x : Cube) : E := toLp 2 fun i => (x i).val

theorem continuous_unbox : Continuous unbox :=
  (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

def active (s : ℕ) (p : Ambient) : Active s := (unbox p.1,digits s p.2)

theorem continuous_active (s : ℕ) : Continuous (active s) :=
  (continuous_unbox.comp continuous_fst).prodMk (continuous_observe s).snd

lemma integral_annulus (g : E → ℝ) (hg : Continuous g) :
    (∫ x, g x ∂annulusLaw) =
      (∫ x in shell, g (unbox (toCube x))) / volume.real shell := by
  have h := (PiLp.volume_preserving_toLp Axis).restrict_preimage annulus_measurable
  rw [show toLp 2 ⁻¹' annulus = shell from Set.ext fun x => (shell_iff x).symm] at h
  rw [annulusLaw,integral_smul_measure,← h.map_eq,
    integral_map h.measurable.aemeasurable hg.aestronglyMeasurable,smul_eq_mul,
    ENNReal.toReal_inv,annulus_mass,div_eq_mul_inv,mul_comm]
  congr 1
  refine setIntegral_congr_fun shell_measurable fun x hx => ?_
  refine congrArg g ?_
  ext i
  exact (congrArg Subtype.val
    (Set.projIcc_of_mem (by norm_num) (abs_le.mp (shell_bound hx i)))).symm

variable {s : ℕ} (T : Finset (Digits s))

def merge (p : ↥T × E) : Active s := (p.2,p.1.val)

theorem merge_measurable : Measurable (merge T) :=
  measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst)

lemma integral_uniform_real (g : ↥T → ℝ) : (∫ z, g z ∂uniform ↥T) =
    (∑ z, g z) / T.card := by
  rw [uniform,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,Fintype.card_coe,div_eq_mul_inv,mul_comm]

theorem integral_merge [Nonempty ↥T] (f : BoundedContinuousFunction (Active s) ℝ) :
    (∫ y, f y ∂((uniform ↥T).prod annulusLaw).map (merge T)) =
      (∑ t ∈ T, (∫ x in shell, f (unbox (toCube x),t)) / volume.real shell) / T.card := by
  have hm := f.continuous.measurable.comp (merge_measurable T)
  have hi : Integrable (fun p => f (merge T p)) ((uniform ↥T).prod annulusLaw) :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [integral_map (merge_measurable T).aemeasurable f.continuous.aestronglyMeasurable,
    integral_prod _ hi,integral_uniform_real]
  congr 1
  rw [← Finset.sum_coe_sort T (fun t => (∫ x in shell, f (unbox (toCube x),t)) /
    volume.real shell)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc : Continuous (fun x : E => (x,t.val)) := continuous_id.prodMk continuous_const
  exact integral_annulus (fun x => f (x,t.val)) (f.continuous.comp hc)

namespace Cylinders

variable (A : Cylinders) {j : ℕ}

theorem active_law (h : j ≤ s) :
    MeasurePreserving (merge (A.allowed j s))
      ((uniform ↥(A.allowed j s)).prod annulusLaw)
      ((A.level j).map (active s) : Measure (Active s)) := by
  let _ : Nonempty ↥(A.allowed j s) := (A.allowed_nonempty j s).to_subtype
  refine ⟨merge_measurable _,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  let g : BoundedContinuousFunction (Cube × Digits s) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => f (unbox p.1,p.2),
      f.continuous.comp ((continuous_unbox.comp continuous_fst).prodMk continuous_snd)⟩
  have he := A.level_average h g
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_observe s).measurable.aemeasurable g.continuous.aestronglyMeasurable]
      at he
  rw [integral_merge,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_active s).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact he.symm

end Cylinders

def projected (P : ProbabilityMeasure Marked) (s : ℕ) : ProbabilityMeasure (Active s × Bool) :=
  P.map (fun p => (active s p.1,p.2))

theorem projected_marginal (P : ProbabilityMeasure Marked) :
    (projected P s).map Prod.fst = (P.map Prod.fst).map (active s) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable (fun p : Marked => (active s p.1,p.2)) := (((continuous_active s).comp (continuous_fst (Y := Bool))).prodMk
    continuous_snd).measurable
  simp only [projected,ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst hm,
    Measure.map_map (continuous_active s).measurable measurable_fst]
  rfl

theorem projected_selected (P : ProbabilityMeasure Marked) :
    MeasurePreserving (active s) (Transfer.selected P) (Transfer.selected (projected P s)) := by
  have hm : Measurable (fun p : Marked => (active s p.1,p.2)) := (((continuous_active s).comp (continuous_fst (Y := Bool))).prodMk
    continuous_snd).measurable
  refine ⟨(continuous_active s).measurable,?_⟩
  have hb : MeasurableSet {p : Active s × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  rw [Transfer.selected,Transfer.selected,projected,ProbabilityMeasure.toMeasure_map,
    Measure.restrict_map hm hb,
    Measure.map_map measurable_fst hm,Measure.map_map (continuous_active s).measurable measurable_fst]
  rfl

end FiniteBorsuk.Hurwitz.Lattice
