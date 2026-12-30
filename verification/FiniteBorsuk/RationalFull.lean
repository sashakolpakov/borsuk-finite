import FiniteBorsuk.RationalSamples

/-! A surviving sample forces the cover obstruction at the diameter
of the entire height set. Use all representatives as the index set. -/
open Configuration Selection
open FiniteBorsuk.RationalProjector
namespace PointCount.Paper
attribute [local instance] Sieve.vectorEq

def FullMetric : Prop :=
  let S := Set.range (point ∘ A.get)
  S.Finite ∧ (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
  Metric.diam S = Real.sqrt 2 ∧
  ¬ ∃ P : Fin 45 → Set Ambient, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S

theorem full_metric_of_sample {s : List Vector9} (hs : s ∈ samples) : FullMetric := by
  have sub : s ⊆ A := ((BooleanCount.mem_ordered nodup).mp hs).2.2.1
  have nz (i : Fin s.length) : s.get i ≠ 0 := nonzero _ (sub (s.get_mem i))
  have lift (i : Fin s.length) : ∃ j : Fin A.length, A.get j = s.get i :=
    List.get_of_mem (sub (s.get_mem i))
  choose f hf using lift
  obtain ⟨_,_,_,mono,_⟩ :=
    tuple_coordinates nodup (v := id) (m := pow10 16000000) (power_pos _) nonzero distinct hs
  apply obstruction A.get (fun i => nonzero _ (A.get_mem i))
  intro c
  obtain ⟨i,j,_,same,d⟩ := mono (c ∘ f)
  refine ⟨f i,f j,same,?_⟩
  rw [hf i,hf j]
  exact (squaredDistance_orthogonal (nz i) (nz j)).mp d

end PointCount.Paper
