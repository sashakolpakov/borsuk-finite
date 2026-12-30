import PointCount.Coordinates
import Reduction

/-!
# Rational projectors in Euclidean 44-space

The quantitative library works over ℚ. This file identifies its exact
sum of squares with the metric of the ambient real Euclidean space.
The bound on distances and orthogonality criterion hold for any two
nonzero integer vectors, with no conditions on their heights.
-/

noncomputable section

namespace FiniteBorsuk.RationalProjector
open PointCount Configuration

abbrev Ambient := EuclideanSpace ℝ (Fin 44)

def realize (q : Fin 44 → ℚ) : Ambient := WithLp.toLp 2 (fun j => (q j : ℝ))

theorem dist_sq (p q : Fin 44 → ℚ) :
    dist (realize p) (realize q) ^ 2 = (squaredDistance p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, squaredDistance, ← Fin.sum_univ_def, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.dist_eq, sq_abs, Rat.cast_pow, Rat.cast_sub]
  rfl

def point (x : Vector9) := realize (coordinates x)

theorem rational (x : Vector9) (i : Fin 44) : ∃ q : ℚ, point x i = (q : ℝ) :=
  ⟨coordinates x i, rfl⟩

theorem dist_le {x y : Vector9} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x) (point y) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt dist_nonneg (by norm_num), point, point, dist_sq,
      squaredDistance_formula hx hy]
  have ha : 0 < (dot x x : ℚ) := by exact_mod_cast dot_pos hx
  have hb : 0 < (dot y y : ℚ) := by exact_mod_cast dot_pos hy
  have h : 2 - 2 * (dot x y : ℚ)^2 / ((dot x x : ℚ) * (dot y y : ℚ)) ≤ 2 :=
    sub_le_self _ (by positivity)
  exact_mod_cast h

theorem dist_eq_iff {x y : Vector9} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x) (point y) = Real.sqrt 2 ↔ dot x y = 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    point, point, dist_sq, ← squaredDistance_orthogonal hx hy]
  exact_mod_cast Iff.rfl

/-- Taking a range collapses repeated rational lines. Any cover of this
range pulls back to a coloring on the original index set. -/
theorem obstruction {ι : Type} [Fintype ι] (v : ι → Vector9)
    (nz : ∀ i, v i ≠ 0)
    (force : ∀ c : ι → Fin 45, ∃ i j, c i = c j ∧ dot (v i) (v j) = 0) :
    let S := Set.range (point ∘ v)
    S.Finite ∧ (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
      Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin 45 → Set Ambient, (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S := by
  let f := point ∘ v
  have fin : (Set.range f).Finite := Set.finite_range f
  have diam : Metric.diam (Set.range f) = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact dist_le (nz i) (nz j)
    · obtain ⟨i, j, _, hz⟩ := force (fun _ => 0)
      rw [← (dist_eq_iff (nz i) (nz j)).mpr hz]
      exact Metric.dist_le_diam_of_mem fin.isBounded
        (Set.mem_range_self i) (Set.mem_range_self j)
  refine ⟨fin, ?_, diam, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact rational (v i)
  · rintro ⟨P, hp, small⟩
    have covers (i : ι) : ∃ a, f i ∈ P a := by
      rw [← Set.mem_iUnion, hp]
      exact Set.mem_range_self i
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice covers
    obtain ⟨i, j, same, hz⟩ := force c
    have sub : P (c j) ⊆ Set.range f := by
      rw [← show (⋃ a, P a) = Set.range f from hp]
      exact Set.subset_iUnion P _
    have hdist : dist (f i) (f j) = Real.sqrt 2 := (dist_eq_iff (nz i) (nz j)).mpr hz
    have hi : f i ∈ P (c j) := same ▸ hc i
    have low := Metric.dist_le_diam_of_mem (fin.subset sub).isBounded hi (hc j)
    rw [hdist, ← diam] at low
    exact (small (c j)).not_ge low

end FiniteBorsuk.RationalProjector
