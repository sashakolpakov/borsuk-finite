import PointCount.Centers
import PointCount.Coordinates
import PointCount.PointAlgebra
import PointCount.PrefixArcDual
import PointCount.PrefixArcLift
import PointCount.PrefixKernel
import PointCount.Weighted

/-!
Theorem 1 of the dimension-44 manuscript. The size of the concrete
height sieve, the exact description of the points counted, and the
geometry of every such point are unconditional here. The counting
theorems take the induced edge estimate from Section 7 as input.
FiniteBorsuk.HeightProof proves that input for the published sieve.
FiniteBorsuk.HeightConclusions gives the unconditional conclusions.
-/

set_option autoImplicit false

namespace PointCount.Paper
open Configuration Selection SieveData Projector
attribute [local instance] Sieve.vectorEq
local notation "sampleSize" => pow10 16000000

/-- Ordered tuples of rational matrices, with the literal sieve as input. -/
noncomputable def points := projectorTuples A id sampleSize

/-- The number of distinct trace-one projectors equals the sieve cardinality. -/
theorem input_count : (A.map P).Nodup ∧ (A.map P).length = n := by
  refine ⟨?_, List.length_map _⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ nodup
  intro x y hx hy ne eq
  exact distinct x hx y hy ne ((eq_iff_sameLine (nonzero x hx) (nonzero y hy)).mp eq)

theorem points_nodup : points.Nodup :=
  projectorTuples_nodup (v := id) nodup nonzero distinct

theorem points_length : points.length = samples.length :=
  projectorTuples_length A id sampleSize

/-- The explicit basis of the Boolean quotient is indexed by valid
subsets, including the multiplicities in the second defining sum. -/
theorem algebra_count :
    points.length = BooleanCount.fact sampleSize *
      (BooleanAlgebra.basis A sampleSize (independentSets A id sampleSize)
        (crossSupports A id)).length :=
  projector_basis_count (v := id) nodup nonzero sampleSize

theorem membership {t : List Matrix} :
    t ∈ points ↔
      t.Nodup ∧ t.length = sampleSize ∧ t ⊆ A.map P ∧
      (∀ a : List Matrix, a.Sublist t → a.length = (sampleSize+44)/45 →
        ∃ i ∈ a, ∃ j ∈ a, i ≠ j ∧ trace (mul i j) = 0) ∧
      (∀ a b : List Matrix, a.Sublist t → b.Sublist t → (a ++ b).Nodup →
        a.length = 10 → b.length = 10 → ∃ i ∈ a, ∃ j ∈ b, trace (mul i j) ≠ 0) :=
  mem_projectorTuples_iff (v := id) (m := sampleSize) nodup nonzero distinct

theorem lies_in_variety {t : List Matrix} (mem : t ∈ points) :
    ∀ X ∈ t, (∀ i j, X i j = X j i) ∧ mul X X = X ∧ trace X = 1 := by
  intro X hX
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((membership.mp mem).2.2.1 hX)
  exact ⟨symmetric x, idempotent (nonzero _ hx), trace_one (nonzero _ hx)⟩

private theorem ordered_upper {α : Type} [DecidableEq α] (u : List α) (k : Nat)
    (fs : List (List α)) : (BooleanCount.ordered u k fs).length ≤ falling u.length k := by
  rw [BooleanCount.ordered_length, ← factorial_choose, ← BooleanCount.layer_length]
  exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

theorem upper_bound : points.length ≤ falling n sampleSize := by
  rw [points_length]
  exact ordered_upper A sampleSize (independentSets A id sampleSize ++ bicliques A id)

/-- Lower and upper bounds in the paper, on the projector tuples themselves. -/
theorem point_count (edges : HeightEdges M (pow10 4000000) u v) :
    (pow10 1000 - 1) * falling n sampleSize < pow10 1000 * points.length ∧
    points.length ≤ falling n sampleSize := by
  rw [points_length]
  exact (count edges).2

/-- A counted point gives a concrete list of m distinct points in ℚ⁴⁴. -/
theorem geometry {t : List Matrix} (mem : t ∈ points) :
    ∃ s : List Vector9, t = s.map P ∧ s.length = sampleSize ∧
      let p := coordinates ∘ s.get
      Function.Injective p ∧
      (∀ i j, squaredDistance (p i) (p j) ≤ 2 ∧ (i ≠ j → 0 < squaredDistance (p i) (p j))) ∧
      (∀ col : Fin s.length → Fin 45, ∃ i j, i ≠ j ∧ col i = col j ∧
        squaredDistance (p i) (p j) = 2) ∧
      ¬ ∃ a b, TenEach a b ∧ ∀ i ∈ a, ∀ j ∈ b, squaredDistance (p i) (p j) = 2 := by
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
  exact ⟨s, eq.symm, tuple_coordinates nodup (v := id) (power_pos _) nonzero distinct hs⟩

theorem full_obstruction (edges : HeightEdges M (pow10 4000000) u v)
    (col : (Fin 44 → Rat) → Fin 45) :
    ∃ x ∈ A, ∃ y ∈ A, coordinates x ≠ coordinates y ∧
      col (coordinates x) = col (coordinates y) ∧
      squaredDistance (coordinates x) (coordinates y) = 2 := by
  obtain ⟨s, hs⟩ := exists_sample edges
  have sub := ((mem_tuples_iff (v := id) (m := sampleSize) nodup).mp hs).2.2.1
  obtain ⟨_, inj, _, mono, _⟩ := tuple_coordinates nodup (v := id) (m := sampleSize)
    (power_pos _) nonzero distinct hs
  obtain ⟨i,j,ne,same,d⟩ := mono (col ∘ coordinates ∘ s.get)
  exact ⟨_, sub (s.get_mem i), _, sub (s.get_mem j), fun eq => ne (inj eq), same, d⟩

end PointCount.Paper
