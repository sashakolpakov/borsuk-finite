import FiniteBorsuk.HeightProof
import PointCount
import FiniteBorsuk.HeightSelector
import FiniteBorsuk.RationalFull

/-!
Theorem 1 of Hexagon 2612.08623v2. The count here is on the list of
ordered projector tuples itself. Every entry admits the metric realization
in real Euclidean space with rational coordinates, including the stated
exclusion of complete bipartite graphs.
-/
open PointCount Configuration Selection
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

/-- The deterministic completion-count algorithm selects a specific witness. -/
theorem selected_sample : HeightSelector.chosen ∈ Paper.samples :=
  HeightSelector.chosen_mem height_edges

theorem selected_metric : Paper.EuclideanSample HeightSelector.chosen :=
  Paper.sample_metric selected_sample

theorem full_metric : Paper.FullMetric :=
  Paper.full_metric_of_sample selected_sample

theorem point_count :
    (pow10 1000 - 1) * falling Paper.n (pow10 16000000) < pow10 1000 * Paper.points.length ∧
    Paper.points.length ≤ falling Paper.n (pow10 16000000) :=
  Paper.point_count height_edges

theorem full_obstruction (col : (Fin 44 → ℚ) → Fin 45) :
    ∃ x ∈ Paper.A, ∃ y ∈ Paper.A, coordinates x ≠ coordinates y ∧
      col (coordinates x) = col (coordinates y) ∧
      squaredDistance (coordinates x) (coordinates y) = 2 :=
  Paper.full_obstruction height_edges col

theorem every_point {t : List Projector.Matrix} (ht : t ∈ Paper.points) :
    ∃ s ∈ Paper.samples, t = s.map Projector.P ∧ Paper.EuclideanSample s := by
  obtain ⟨s,hs,e⟩ := List.mem_map.mp ht
  exact ⟨s,hs,e.symm,Paper.sample_metric hs⟩

theorem theorem_one :
    (pow10 35500000 < Paper.n ∧ Paper.n < pow10 36000000) ∧
    Paper.points.Nodup ∧
    ((pow10 1000 - 1) * falling Paper.n (pow10 16000000) < pow10 1000 * Paper.points.length ∧
      Paper.points.length ≤ falling Paper.n (pow10 16000000)) ∧
    (∀ t ∈ Paper.points, ∃ s ∈ Paper.samples,
      t = s.map Projector.P ∧ Paper.EuclideanSample s) ∧
    (∃ s ∈ Paper.samples, Paper.EuclideanSample s) ∧
    Paper.FullMetric ∧
    ∀ col : (Fin 44 → ℚ) → Fin 45, ∃ x ∈ Paper.A, ∃ y ∈ Paper.A, coordinates x ≠ coordinates y ∧
      col (coordinates x) = col (coordinates y) ∧
      squaredDistance (coordinates x) (coordinates y) = 2 :=
  ⟨Paper.size,Paper.points_nodup,point_count,fun _ ht => every_point ht,
    exact_sample,full_metric,full_obstruction⟩

end FiniteBorsuk.Height

namespace FiniteBorsuk
open RationalProjector

/-- Euclidean statement with the published size, indexed without
reference to the sieve, the extraction algorithm or the quotient. -/
theorem finite_dim_44_exact :
    ∃ p : Fin (pow10 16000000) → EuclideanSpace ℝ (Fin 44),
    let S := Set.range p
    Function.Injective p ∧ S.Finite ∧ S.ncard = pow10 16000000 ∧
    (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
    Metric.diam S = Real.sqrt 2 ∧
    (¬ ∃ P : Fin 45 → Set (EuclideanSpace ℝ (Fin 44)), (⋃ a, P a) = S ∧
      ∀ a, Metric.diam (P a) < Metric.diam S) ∧
    ¬ ∃ a b, TenEach a b ∧ ∀ i ∈ a, ∀ j ∈ b, dist (p i) (p j) = Metric.diam S := by
  let t := HeightSelector.chosen
  have h : Paper.EuclideanSample t := Height.selected_metric
  let p := point ∘ t.get
  have eq : t.length = pow10 16000000 := by
    have hc : (Set.range p).ncard = pow10 16000000 := h.2.2.1
    rw [Set.ncard_range_of_injective (show Function.Injective p from h.1),
      Nat.card_eq_fintype_card,Fintype.card_fin] at hc
    exact hc
  let G (n : ℕ) := ∃ f : Fin n → Ambient,
    let S := Set.range f
    Function.Injective f ∧ S.Finite ∧ S.ncard = pow10 16000000 ∧
    (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧ Metric.diam S = Real.sqrt 2 ∧
    (¬ ∃ P : Fin 45 → Set Ambient, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S) ∧
    ¬ ∃ a b, TenEach a b ∧ ∀ i ∈ a, ∀ j ∈ b, dist (f i) (f j) = Metric.diam S
  exact (congrArg G eq).mp (show G t.length from ⟨p,h⟩)

end FiniteBorsuk
