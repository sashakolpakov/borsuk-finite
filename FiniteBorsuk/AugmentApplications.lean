module

public import FiniteBorsuk.Applications
public import FiniteBorsuk.Augment

/-!
# Conditional finite lower bounds in every dimension 44 + k

The empirical measure and incidence hypotheses are precisely those of
Applications. The original lists need no new estimates in higher dimension.
-/

@[expose] public noncomputable section
open MeasureTheory Real
namespace FiniteBorsuk.Transfer

variable {Y B T D : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

open Finite44 in
theorem real_augmented_from_estimates (L : Lists Y Vec)
    (hv : ∀ j r i, L.vector j r i ≠ 0)
    (H : Inputs L (fun x y => dot x y ≠ 0)
      ((∫ x in 0..(π/2), sin x ^ 7)⁻¹ * (∫ x in 0..(π/4), sin x ^ 7)) T B D)
    (k : ℕ) : Augment.Obstruction (44+k) (45+k) := by
  classical
  rw [realCap] at H
  obtain ⟨j,r,h⟩ := H.proportion cap_lt
  let v := L.vector j r
  apply augment_ratio k v (hv j r)
  have hn : (Finset.univ.filter (Independent v)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Independent]⟩⟩
  obtain ⟨s,hs,heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  have hmax : independenceNumber v = s.card := heq
  rw [hmax,Fintype.card_fin]
  exact h s (Finset.mem_filter.mp hs).2

open Finite44.Quaternionic in
theorem quaternionic_augmented_from_estimates (L : Lists Y Vec)
    (hv : ∀ j r i, L.vector j r i ≠ 0)
    (H : Inputs L (fun x y => form x y ≠ 0)
      (∫ s in (0 : ℝ)..(1/2), 72 * (1-s) * s ^ 7) T B D)
    (k : ℕ) : Augment.Obstruction (44+k) (51+k) := by
  classical
  rw [quaternionicCap] at H
  obtain ⟨j,r,h⟩ := H.proportion cap_lt
  let v := L.vector j r
  apply augment_ratio k v (hv j r)
  have hn : (Finset.univ.filter (Independent v)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Independent]⟩⟩
  obtain ⟨s,hs,heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  have hmax : independenceNumber v = s.card := heq
  rw [hmax,Fintype.card_fin]
  exact h s (Finset.mem_filter.mp hs).2

end FiniteBorsuk.Transfer
