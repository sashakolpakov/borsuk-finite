module

public import FiniteBorsuk.Marked
public import FiniteBorsuk.CapIntegrals
public import Quaternionic

/-!
# Conditional applications of the analytic transfer

The hypotheses are on the empirical distributions of specified lists, not
on their independence numbers. Neither theorem below constructs the lists
or proves the Estimates and Incidence fields for the arithmetic samples.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace FiniteBorsuk.Transfer

variable {Y B T D : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

open Finite44 in
theorem real_from_estimates (L : Lists Y Vec)
    (hv : ∀ j r i, L.vector j r i ≠ 0)
    (H : Inputs L (fun x y => dot x y ≠ 0)
      ((∫ x in 0..(π/2), sin x ^ 7)⁻¹ * (∫ x in 0..(π/4), sin x ^ 7)) T B D) :
    Counterexample := by
  classical
  rw [realCap] at H
  obtain ⟨j, r, h⟩ := H.proportion cap_lt
  let v := L.vector j r
  apply reduction v (hv j r)
  have hn : (Finset.univ.filter (Independent v)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Independent]⟩⟩
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  have hmax : independenceNumber v = s.card := heq
  rw [hmax, Fintype.card_fin]
  exact h s (Finset.mem_filter.mp hs).2

open Finite44.Quaternionic in
theorem quaternionic_from_estimates (L : Lists Y Vec)
    (hv : ∀ j r i, L.vector j r i ≠ 0)
    (H : Inputs L (fun x y => form x y ≠ 0)
      (∫ s in (0 : ℝ)..(1/2), 72 * (1-s) * s ^ 7) T B D) :
    Counterexample := by
  classical
  rw [quaternionicCap] at H
  obtain ⟨j, r, h⟩ := H.proportion cap_lt
  let v := L.vector j r
  apply reduction v (hv j r)
  have hn : (Finset.univ.filter (Independent v)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Independent]⟩⟩
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  have hmax : independenceNumber v = s.card := heq
  rw [hmax, Fintype.card_fin]
  exact h s (Finset.mem_filter.mp hs).2

end FiniteBorsuk.Transfer
