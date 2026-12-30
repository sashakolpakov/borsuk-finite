import FiniteBorsuk.HeightBoundary

/-!
A packing estimate for the two polar tips of a ball. Translate the
cutting planes to the origin. The two tips then fit in opposite
halves of a single ball of radius 0.44s. The resulting bound 0.0007
is sufficient after allowing the marginal balancing loss 0.00024.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height

def tip (x e : Space) (s : ℝ) :=
  ball x s ∩ {z | (899/1000)*s < ⟪z-x,e⟫}

private def moved (x e : Space) (s : ℝ) :=
  (fun z => x + ((899/1000)*s) • e + z) ⁻¹' tip x e s

private theorem moved_measurable (x e : Space) (s : ℝ) :
    MeasurableSet (moved x e s) := by
  have cont : Continuous (fun z => ⟪z-x,e⟫) := (continuous_id.sub continuous_const).inner
    continuous_const
  exact (measurable_const.add measurable_id)
    (isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const cont.measurable))

private theorem moved_volume (x e : Space) (s : ℝ) :
    volume.real (moved x e s) = volume.real (tip x e s) := by
  rw [Measure.real,moved,measure_preimage_add]
  rfl

private theorem moved_side {x e z : Space} {s : ℝ} (he : ‖e‖ = 1) (hs : 0 < s)
    (hz : z ∈ moved x e s) :
    0 < ⟪z,e⟫ ∧ z ∈ ball (0:Space) (44/100*s) := by
  let a := (899/1000:ℝ)*s
  change (x + a • e + z) ∈ ball x s ∧ a < ⟪(x + a • e + z)-x,e⟫ at hz
  have h := hz.1
  have k := hz.2
  rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left] at h
  rw [add_assoc,add_sub_cancel_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,he,one_pow,mul_one] at k
  have pos : 0 < ⟪z,e⟫ := by linarith
  have ha : 0 < a := by unfold a; positivity
  have sq := pow_le_pow_left₀ (norm_nonneg _) h.le 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ha,he,mul_one,
    real_inner_smul_left,real_inner_comm z e] at sq
  have nn := mul_pos ha pos
  dsimp [a] at sq nn
  refine ⟨pos,?_⟩
  rw [mem_ball,dist_zero_right]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  nlinarith only [sq,nn,sq_nonneg s]

theorem tip_volume {e : Space} (he : ‖e‖ = 1) (x : Space) {s : ℝ} (hs : 0 < s) :
    volume.real (tip x e s ∪ tip x (-e) s) ≤ 7/10000 * volume.real (ball x s) := by
  have en : ‖-e‖ = 1 := by rwa [norm_neg]
  have dis : Disjoint (moved x e s) (moved x (-e) s) := by
    refine disjoint_left.mpr fun z hz hn => ?_
    have l := (moved_side he hs hz).1
    have r := (moved_side en hs hn).1
    rw [inner_neg_right] at r
    linarith
  have sub : moved x e s ∪ moved x (-e) s ⊆ ball (0:Space) (44/100*s) := by
    rintro z (hz | hz)
    · exact (moved_side he hs hz).2
    · exact (moved_side en hs hz).2
  have fin : volume (ball (0:Space) (44/100*s)) ≠ ⊤ := measure_ball_lt_top.ne
  have le := measureReal_mono (μ := volume) sub fin
  rw [measureReal_union dis (moved_measurable _ _ _)
    (measure_ne_top_of_subset (subset_union_left.trans sub) fin)
    (measure_ne_top_of_subset (subset_union_right.trans sub) fin),moved_volume,moved_volume] at le
  apply le_trans ((measureReal_union_le _ _).trans le)
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ball_volume _ (by positivity),
    ball_volume _ hs.le,mul_pow,← mul_assoc (7/10000:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : ((44:ℝ)/100)^9 ≤ 7/10000) (by positivity))
      measureReal_nonneg

end FiniteBorsuk.Height
