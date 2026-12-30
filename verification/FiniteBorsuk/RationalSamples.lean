import FiniteBorsuk.RationalMetric
import PointCount.Paper

/-! The Euclidean conclusion for each surviving sample of Theorem 1. -/

noncomputable section
open Configuration Selection
open FiniteBorsuk.RationalProjector
namespace PointCount.Paper

attribute [local instance] Sieve.vectorEq

/-- The range has the stated cardinality in Euclidean space. The last
condition uses indices, which identify the vertices bijectively. -/
def EuclideanSample (s : List Vector9) : Prop :=
  let p := point ∘ s.get
  let S := Set.range p
  Function.Injective p ∧ S.Finite ∧ S.ncard = pow10 16000000 ∧
    (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
    Metric.diam S = Real.sqrt 2 ∧
    (¬ ∃ P : Fin 45 → Set Ambient, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S) ∧
    ¬ ∃ a b, TenEach a b ∧ ∀ i ∈ a, ∀ j ∈ b, dist (p i) (p j) = Metric.diam S

theorem sample_metric {s : List Vector9} (hs : s ∈ samples) : EuclideanSample s := by
  have sub : s ⊆ A :=
    ((BooleanCount.mem_ordered nodup).mp hs).2.2.1
  have nz (i : Fin s.length) : s.get i ≠ 0 := nonzero _ (sub (s.get_mem i))
  obtain ⟨len,inj,_,mono,free⟩ :=
    tuple_coordinates nodup (v := id) (m := pow10 16000000) (power_pos _) nonzero distinct hs
  have hforce (c : Fin s.length → Fin 45) :
      ∃ i j, c i = c j ∧ dot (s.get i) (s.get j) = 0 := by
    obtain ⟨i,j,_,same,d⟩ := mono c
    exact ⟨i,j,same,(squaredDistance_orthogonal (nz i) (nz j)).mp d⟩
  obtain ⟨fin,rat,diam,noCover⟩ := obstruction s.get nz hforce
  have hi : Function.Injective (point ∘ s.get) := by
    intro i j he
    apply inj
    funext t
    apply (Rat.cast_injective : Function.Injective ((↑) : ℚ → ℝ))
    exact congrArg (fun p : Ambient => p t) he
  refine ⟨hi,fin,?_,rat,diam,noCover,?_⟩
  · rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact len
  · rintro ⟨a,b,h,edges⟩
    refine free ⟨a,b,h,fun i ha j hb => ?_⟩
    have d := edges i ha j hb
    rw [diam] at d
    exact (squaredDistance_orthogonal (nz i) (nz j)).mpr ((dist_eq_iff (nz i) (nz j)).mp d)

end PointCount.Paper
