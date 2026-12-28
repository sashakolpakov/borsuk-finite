module

public import FiniteBorsuk.MatrixCylinder
public import FiniteBorsuk.MatrixSplitChart
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# The group of compatible split parameters

Reduction of integral triples gives surjectivity at every level.
Haar measure on the inverse limit will be the arithmetic factor
of the limiting matrix distribution.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open MeasureTheory Filter Topology
open scoped ENNReal Classical


variable {k b i j : ℕ}
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

abbrev Level (k b j : ℕ) := Point k b (ZMod j.factorial)

instance levelTopology (k b j : ℕ) : TopologicalSpace (Level k b j) := ⊥
instance levelDiscrete (k b j : ℕ) : DiscreteTopology (Level k b j) := ⟨rfl⟩

def red (h : i ≤ j) := ZMod.castHom (Nat.factorial_dvd_factorial h) (ZMod i.factorial)

def truncate (h : i ≤ j) : Level k b j →* Level k b i := Point.map (red h)

def liftAt (j : ℕ) : Point k b ℤ →* Level k b j := Point.map (Int.castRingHom _)

theorem truncate_lift (h : i ≤ j) (p : Point k b ℤ) :
    truncate h (liftAt j p) = liftAt i p := by
  apply Point.ext <;> ext <;> simp [truncate, liftAt]

def tower (k b : ℕ) : Subgroup (∀ j, Level k b j) where
  carrier := {x | ∀ i j (h : i ≤ j), truncate h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := by
    intro x y hx hy i j h
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx i j h) (hy i j h))
  inv_mem' := by
    intro x hx i j h
    exact (map_inv _ _).trans (congrArg Inv.inv (hx i j h))

abbrev Base (k b : ℕ) := ↥(tower k b)

instance compact (k b : ℕ) : CompactSpace (Base k b) := by
  have hc : IsClosed (tower k b : Set (∀ j, Level k b j)) := by
    change IsClosed {x : ∀ j, Level k b j | ∀ i j (h : i ≤ j), truncate h (x j) = x i}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
    exact isClosed_eq ((continuous_of_discreteTopology (f := truncate h)).comp
      (continuous_apply j)) (continuous_apply i)
  exact isCompact_iff_compactSpace.mp hc.isCompact

abbrev baseMetric (k b : ℕ) : MetricSpace (Base k b) := by
  have h₁ : SecondCountableTopology (Base k b) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have h₂ : TopologicalSpace.MetrizableSpace (Base k b) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  exact TopologicalSpace.metrizableSpaceMetric (Base k b)

abbrev baseMeas (k b : ℕ) : MeasurableSpace (Base k b) := borel _
attribute [local instance] baseMetric baseMeas
instance baseBorel (k b : ℕ) : BorelSpace (Base k b) := ⟨rfl⟩

def project (j : ℕ) : Base k b →* Level k b j where
  toFun x := x.val j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_project (j : ℕ) : Continuous (project (k := k) (b := b) j) :=
  (continuous_apply j).comp continuous_subtype_val

theorem onto (j : ℕ) : Function.Surjective (project (k := k) (b := b) j) := by
  intro x
  have hs : Function.Surjective (liftAt (k := k) (b := b) j) :=
    Point.map_surjective _ (ZMod.ringHom_surjective _)
  obtain ⟨y,hy⟩ := hs x
  exact ⟨⟨fun i => liftAt i y, fun _ _ h => truncate_lift h y⟩, hy⟩

theorem cylinder {U : Set (Base k b)} (hU : IsOpen U) (h₀ : 1 ∈ U) :
    ∃ i, ∀ x : Base k b, project i x = 1 → x ∈ U := by
  have h := hU.mem_nhds h₀
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨W,hW,hw⟩ := Filter.mem_comap.mp h
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I,T,hT,hs⟩ := hW
  let j := I.sup id
  refine ⟨j, fun x hx => hw (hs ?_)⟩
  intro i hi
  have hle : i ≤ j := Finset.le_sup (f := id) hi
  have he : x.val i = 1 := by
    have hp : x.val j = 1 := hx
    rw [← x.prop i j hle, hp, map_one]
  simpa only [he] using (mem_of_mem_nhds (hT i) : (1 : Level k b i) ∈ T i)

def law (k b : ℕ) : Measure (Base k b) :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

instance law_probability (k b : ℕ) : IsProbabilityMeasure (law k b) where
  measure_univ := by unfold law; exact Measure.haarMeasure_self

instance law_haar (k b : ℕ) : (law k b).IsHaarMeasure := by
  unfold law
  infer_instance

end FiniteBorsuk.MatrixModel.Split
