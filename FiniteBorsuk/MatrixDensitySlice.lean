module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Tactic.FieldSimp

/-!
# From incidence-null sets to compact independent sets

At a forbidden pair of Lebesgue density points, the two bounds on
restricted marginals make the exceptional mass negligible compared
with the lower bound on the joint mass. This also works on the diagonal.
The compact approximation is for any locally finite weight absolutely
continuous with respect to the reference Haar measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Topology Module
open scoped ENNReal

namespace FiniteBorsuk.MatrixModel.Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The dimension d of a fiber and both comparison constants may depend
on the pair. For an incidence submersion of codimension h one takes
d = dim E − h. -/
def DensityBounds (μ : Measure E) (Γ : Measure (E × E))
    (K : Set E) (R : E → E → Prop) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, R x y →
    ∃ (d : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      c * t^(finrank ℝ E + d) ≤ Γ.real (closedBall x t ×ˢ closedBall y t) ∧
      (∀ A : Set E, MeasurableSet A → A ⊆ closedBall x t →
        Γ.real (A ×ˢ closedBall y t) ≤ C * t^d * μ.real A) ∧
      (∀ A : Set E, MeasurableSet A → A ⊆ closedBall y t →
        Γ.real (closedBall x t ×ˢ A) ≤ C * t^d * μ.real A)

variable {μ : Measure E} {Γ : Measure (E × E)}
  {F K : Set E} {R : E → E → Prop}

/-- Density one expressed by normalizing the complement by the n-th
power of the radius. -/
def DensityOne (μ : Measure E) (F : Set E) (x : E) : Prop :=
  Tendsto (fun t : ℝ => μ.real (Fᶜ ∩ closedBall x t) / t^(finrank ℝ E))
    (𝓝[>] 0) (𝓝 0)

theorem ae_densityOne (μ : Measure E) [μ.IsAddHaarMeasure] (hF : MeasurableSet F) :
    ∀ᵐ x ∂μ, x ∈ F → DensityOne μ F x := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hF.compl]
    with x hx
  intro hxF
  rw [indicator_of_notMem (show x ∉ Fᶜ from not_not.mpr hxF)] at hx
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  simp only [Function.comp_def,ENNReal.toReal_div,ENNReal.toReal_zero] at h
  have h' := h.mul_const (μ.real (closedBall (0:E) 1))
  rw [zero_mul] at h'
  have hp : 0 < μ.real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change μ.real (Fᶜ ∩ closedBall x t) / μ.real (closedBall x t) *
      μ.real (closedBall (0:E) 1) = _
  rw [μ.addHaar_real_closedBall' x ht.le]
  field_simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma joint_le [IsFiniteMeasure Γ] {B D : Set E} (hz : Γ (F ×ˢ F) = 0) :
    Γ.real (B ×ˢ D) ≤ Γ.real ((Fᶜ ∩ B) ×ˢ D) + Γ.real (B ×ˢ (Fᶜ ∩ D)) := by
  let U := ((Fᶜ ∩ B) ×ˢ D) ∪ (B ×ˢ (Fᶜ ∩ D))
  have hsub : B ×ˢ D ⊆ U ∪ (F ×ˢ F) := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    by_cases huF : u ∈ F
    · by_cases hvF : v ∈ F
      · exact .inr ⟨huF,hvF⟩
      · exact .inl (.inr ⟨hu,hvF,hv⟩)
    · exact .inl (.inl ⟨⟨huF,hu⟩,hv⟩)
  have h := (measureReal_mono (μ := Γ) hsub).trans (measureReal_union_le _ _)
  rw [show Γ.real (F ×ˢ F) = 0 by simp [measureReal_def,hz],add_zero] at h
  exact h.trans (measureReal_union_le _ _)

omit [FiniteDimensional ℝ E] in
/-- The local hypotheses turn vanishing incidence measure into pointwise
avoidance on the density points. -/
theorem DensityBounds.avoid [IsFiniteMeasure Γ]
    (hb : DensityBounds μ Γ K R) (hF : MeasurableSet F) (hz : Γ (F ×ˢ F) = 0)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hdx : DensityOne μ F x) (hdy : DensityOne μ F y) : ¬ R x y := by
  intro hxy
  obtain ⟨d,c,C,hc,_,hlocal⟩ := hb x hx y hy hxy
  unfold DensityOne at hdx hdy
  have hlim := (hdx.add hdy).const_mul C
  rw [add_zero,mul_zero] at hlim
  apply hc.not_ge
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,hlocal] with t ht hb'
  change 0 < t at ht
  obtain ⟨hl,h₁,h₂⟩ := hb'
  have hu := (hl.trans (joint_le hz)).trans (add_le_add
    (h₁ _ (hF.compl.inter measurableSet_closedBall) inter_subset_right)
    (h₂ _ (hF.compl.inter measurableSet_closedBall) inter_subset_right))
  apply le_of_mul_le_mul_right _ (pow_pos ht (finrank ℝ E + d))
  refine hu.trans_eq ?_
  rw [pow_add]
  field_simp

/-- Approximation in a possibly weighted measure. Taking ν = μ gives
the ordinary volume statement. -/
theorem compact_independent [μ.IsAddHaarMeasure] [IsFiniteMeasure Γ]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] (hν : ν ≪ μ)
    (hb : DensityBounds μ Γ K R) (hK : IsCompact K)
    (hF : MeasurableSet F) (hFK : F ⊆ K) (hz : Γ (F ×ˢ F) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set E, A ⊆ F ∧ IsCompact A ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) ∧
      ν.real F ≤ ν.real A + ε := by
  let bad := {x : E | ¬ (x ∈ F → DensityOne μ F x)}
  let W := toMeasurable ν bad
  have hbad : ν bad = 0 := hν (ae_iff.mp (ae_densityOne μ hF))
  have hw : ν W = 0 := (measure_toMeasurable bad).trans hbad
  have hfin : ν (F \ W) ≠ ∞ :=
    (measure_mono ((sdiff_subset : F \ W ⊆ F).trans hFK)).trans_lt hK.measure_lt_top |>.ne
  obtain ⟨A,hA,hc,ha⟩ := (hF.diff (measurableSet_toMeasurable ν bad)).exists_isCompact_lt_add
    hfin (ENNReal.ofReal_pos.mpr hε).ne'
  have hd (x) (hx : x ∈ A) : DensityOne μ F x := by
    have h : x ∉ bad := fun h => (hA hx).2 (subset_toMeasurable ν bad h)
    exact (not_not.mp h) (hA hx).1
  have hsub : A ⊆ F := hA.trans sdiff_subset
  refine ⟨A,hsub,hc,fun x hx y hy => hb.avoid hF hz (hFK (hsub hx))
      (hFK (hsub hy)) (hd x hx) (hd y hy),?_⟩
  rw [measure_sdiff_null hw] at ha
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩) ha.le
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h
  exact h

/-- Transfer an upper bound for every compact independent set in K to
every measurable subset of K whose self-incidence vanishes. -/
theorem DensityBounds.bound [μ.IsAddHaarMeasure] [IsFiniteMeasure Γ]
    {ν : Measure E} [IsLocallyFiniteMeasure ν] {b : ℝ}
    (hb : DensityBounds μ Γ K R) (hν : ν ≪ μ) (hK : IsCompact K)
    (hcap : ∀ A ⊆ K, IsCompact A → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) → ν.real A ≤ b)
    (hF : MeasurableSet F) (hFK : F ⊆ K) (hz : Γ (F ×ˢ F) = 0) :
    ν.real F ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A,hA,hc,hi,hm⟩ := compact_independent ν hν hb hK hF hFK hz hε
  exact hm.trans (add_le_add_left (hcap A (hA.trans hFK) hc hi) _)

end FiniteBorsuk.MatrixModel.Gauss
