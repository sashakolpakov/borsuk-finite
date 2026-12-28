module

public import FiniteBorsuk.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Lattice.Nat

/-!
# A finite Euclidean net for testing the row bound

A maximal collection of points at mutual distance greater than 1/8
covers the unit sphere at that radius. Comparing disjoint 1/16 balls
to a ball of radius 17/16 bounds the size by 17 to the ambient dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ}

private theorem packing (s : Finset (Space k)) (hu : ∀ u ∈ s, ‖u‖ = 1)
    (hd : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 / 8 < dist u v) :
    s.card ≤ 17^k := by
  let B := fun u : Space k => ball u (1/16)
  have hdis : (s : Set (Space k)).PairwiseDisjoint B := by
    intro u hu' v hv hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have ha := mem_ball.mp hx
    have hb := mem_ball.mp hy
    rw [dist_comm] at ha
    linarith [dist_triangle u x v,hd u hu' v hv hne]
  have hin : (⋃ u ∈ s, B u) ⊆ ball (0 : Space k) (17 * (1/16)) := by
    intro x hx
    obtain ⟨u,hu',hx⟩ := mem_iUnion₂.mp hx
    have ha := mem_ball.mp hx
    have hb := dist_triangle x u 0
    rw [dist_zero_right u,hu u hu'] at hb
    exact mem_ball.mpr (by linarith)
  have hvol : volume.real (ball (0 : Space k) (17 * (1 / 16))) =
      (17 : ℝ)^k * volume.real (B 0) := by
    rw [measureReal_def,Measure.addHaar_ball_mul_of_pos volume _
      (by norm_num : (0:ℝ) < 17),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    simp [Space,B,measureReal_def]
  have hb : 0 < volume.real (B 0) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1/16)).ne'
      measure_ball_ne_top
  have h := measureReal_mono (μ := volume) hin measure_ball_ne_top
  rw [hvol,measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_ne_top)] at h
  have hcenter (u : Space k) : volume.real (B u) = volume.real (B 0) :=
    Measure.addHaar_real_ball_center volume u _
  simp only [hcenter,Finset.sum_const,nsmul_eq_mul] at h
  exact_mod_cast (mul_le_mul_iff_left₀ hb).mp h

theorem unit_net (k : ℕ) : ∃ s : Finset (Space k),
    s.card ≤ 17^k ∧ (∀ u ∈ s, ‖u‖ = 1) ∧
    ∀ u : Space k, ‖u‖ = 1 → ∃ v ∈ s, dist u v ≤ 1/8 := by
  classical
  let S : Set ℕ := {n | ∃ s : Finset (Space k), s.card = n ∧ (∀ u ∈ s, ‖u‖ = 1) ∧
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1/8 < dist u v}
  have hn : S.Nonempty := ⟨0,∅,rfl,by simp⟩
  have hb : BddAbove S := by
    refine ⟨17^k,?_⟩
    rintro n ⟨s,rfl,hu,hd⟩
    exact packing s hu hd
  obtain ⟨s,hs,hu,hd⟩ := Nat.sSup_mem hn hb
  refine ⟨s,packing s hu hd,hu,?_⟩
  intro x hx
  by_contra! hmiss
  have hxs : x ∉ s := fun h => by have hh := hmiss x h; rw [dist_self] at hh; norm_num at hh
  have hmore : (insert x s).card ∈ S := by
    refine ⟨insert x s,rfl,?_,?_⟩
    · intro u h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hx
      · exact hu _ h
    intro u hu' v hv hne
    rcases Finset.mem_insert.mp hu' with rfl|hu''
    · exact hmiss v ((Finset.mem_insert.mp hv).resolve_left hne.symm)
    rcases Finset.mem_insert.mp hv with rfl|hv
    · rw [dist_comm]
      exact hmiss u hu''
    · exact hd u hu'' v hv hne
  have h := le_csSup hb hmore
  rw [Finset.card_insert_of_notMem hxs,hs] at h
  exact (Nat.not_succ_le_self _) h

/-- Controlling an operator on this net costs at most a factor of 8/7
in its norm. The threshold 3ℓ/2 therefore gives an upper bound of 2ℓ. -/
theorem norm_sq_of_net (s : Finset (Space k))
    (hs : ∀ u : Space k, ‖u‖ = 1 → ∃ v ∈ s, dist u v ≤ 1/8)
    (L : Space k →L[ℝ] Space ℓ) (hL : ∀ v ∈ s, ‖L v‖ ^ 2 ≤ 3 * (ℓ:ℝ) / 2) :
    ‖L‖ ^ 2 ≤ 2 * (ℓ:ℝ) := by
  let m := Real.sqrt (3 * (ℓ:ℝ) / 2)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have h : ‖L‖ ≤ m + ‖L‖ * (1/8) := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro u hu
    obtain ⟨v,hv,hd⟩ := hs u hu
    have ht : ‖L v‖ ≤ m := Real.le_sqrt_of_sq_le (hL v hv)
    rw [dist_eq_norm] at hd
    have ha := (L.le_opNorm (u-v)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    rw [map_sub] at ha
    linarith [norm_sub_norm_le (L u) (L v)]
  have hm' : m ^ 2 = 3 * (ℓ:ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hl : ‖L‖ ≤ m * (8/7) := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow,hm'] at hsq
  linarith [Nat.cast_nonneg (α := ℝ) ℓ]

end FiniteBorsuk.MatrixModel.Gauss
