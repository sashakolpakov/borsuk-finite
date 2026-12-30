import FiniteBorsuk.HeightGroupEstimate

/-!
The local edge lemma on the actual sieve. Instantiate the eleven
inequalities of PointCount.LocalCount on every relevant pair of
centers. There is no free analytic hypothesis.
-/
noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height
open Centered HeightArc
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem principal_rate_eq :
    (5/1000:ℝ) * (3/1000) * 3 * (1/1000000)^2 -
      4000 * (1/10^15) * (1/1000000) = 41/10^18 := by norm_num

private def estimates (i E : ℕ) (principal peak : ℝ) : LocalCount.Terms ℝ where
  lam := lambda
  principal := principal
  peak := peak
  outside := oddCost peak
  largeOrder := largeCost M
  extraPower := jumpCost
  minor := minorCost (s i) (rho i) T₄₄ / divisor i
  grid := replacementCost (s i) N₄₄ M T₄₄ / divisor i
  tail := extensionCost (s i) ((J:ℝ)^i) T₄₄ / divisor i
  normalized := ((E:ℝ) / (rho i^2 * (N₄₄:ℝ)^16)) / divisor i

theorem local_inputs {C : List Vector9} (sub : C.Sublist Paper.A) {i : ℕ} (hi : i < 16)
    {o : Tags (J^i)} {x y : Space}
    (hx : x ∈ (empirical sub).good i o) (hy : y ∈ (empirical sub).good i o)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    LocalCount.Inputs ℝ M (J^i) (invS i) N₄₄ (128*M^2)
      (rectangle (Records.orth id) (nearby C i o x) (nearby C i o y)) := by
  let A := nearby C i o x
  let B := nearby C i o y
  let F := level A.toFinset B.toFinset i o
  have mf := (empirical sub).childField_measurable i o
  have cx := (test_goodCenters mf hx).1
  have cy := (test_goodCenters mf hy).1
  obtain ⟨e,he,peak⟩ := peak_exists A.toFinset B.toFinset i o
  have lower : lambda * (41/10^18) ≤ F 1 := level_lower sub hi hx hy hne ho
  have pos : 0 ≤ F e := le_trans (mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 1/2).trans lambda_lower) (by norm_num)) (lower.trans (peak 1 one_good))
  let E := rectangle (Records.orth id) A B
  refine ⟨estimates i E (F 1) (F e),lambda_lower,?_,level_compare C hi cx cy ho o he,
    odd_sq pos,large_sq Paper.prefix_modulus_pos,jump_sq,
    normalized_minor i,normalized_grid i,normalized_tail i,
    group_estimate sub hi o cx cy ho pos peak,normalized_count i E⟩
  rw [principal_rate_eq]
  exact lower

theorem local_bounds : LocalBounds := by
  intro C sub _ i hi o x hx y hy hne ho
  exact local_inputs sub hi hx hy hne ho

theorem height_edges : HeightEdges M N₄₄ u v := edges_of_local local_bounds

theorem sample_count : CountBounds Paper.n (Selection.pow10 16000000) Paper.samples :=
  count_of_local local_bounds

theorem exact_sample : ∃ t ∈ Paper.samples, Paper.EuclideanSample t :=
  sample_of_local local_bounds

end FiniteBorsuk.Height
