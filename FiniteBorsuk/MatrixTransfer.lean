module

public import FiniteBorsuk.Dominated
public import FiniteBorsuk.MatrixGrowth

/-!
# Gaussian weights in the two-limit argument

The score is the marked Gaussian mass minus a multiple of the total
Gaussian mass. Both terms use the same empirical probability measure.
This permits the total weight to vary with both lattice parameters.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace FiniteBorsuk.Transfer

attribute [local instance] boolMetric

variable {Y B T D V : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

def centered (g : BoundedContinuousFunction Y ℝ) (a : ℝ) :
    BoundedContinuousFunction (Y × Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => (weight Y p) * g p.1 - a * g p.1,
      ((weight Y).continuous.mul (g.continuous.comp continuous_fst)).sub
        (continuous_const.mul (g.continuous.comp continuous_fst))⟩

theorem score_centered (g : BoundedContinuousFunction Y ℝ) (a : ℝ)
    (P : ProbabilityMeasure (Y × Bool)) :
    score (centered g a) P = score (centered g 0) P - a * score g (P.map Prod.fst) := by
  have h : ∀ p, centered g a p = centered g 0 p - a * g p.1 := by
    intro p
    change weight Y p * g p.1 - a * g p.1 = weight Y p * g p.1 - 0 * g p.1 - a * g p.1
    simp
  have hi : Integrable (fun p : Y × Bool => g p.1) (P : Measure (Y × Bool)) :=
    (g.integrable _).comp_measurable measurable_fst
  unfold score
  simp_rw [h]
  rw [integral_sub ((centered g 0).integrable _) (hi.const_mul _), integral_const_mul]
  change _ = _ - _ * ∫ y, g y ∂((P : Measure (Y × Bool)).map Prod.fst)
  rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]

theorem score_centered_sample {n : ℕ} [NeZero n] (g : BoundedContinuousFunction Y ℝ)
    (a : ℝ) (p : Fin n → Y) (s : Finset (Fin n)) :
    score (centered g a) (sample p s) =
      (n : ℝ)⁻¹ * ((∑ i ∈ s, g (p i)) - a * ∑ i, g (p i)) := by
  change (∫ y, centered g a y ∂((uniformOn (univ : Set (Fin n))).map (mark p s))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable
    (centered g a).continuous.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  have h (i : Fin n) :
      centered g a (mark p s i) = (if i ∈ s then g (p i) else 0) - a * g (p i) := by
    change (if decide (i ∈ s) then 1 else (0 : ℝ)) * g (p i) - a * g (p i) = _
    by_cases hi : i ∈ s <;> simp [hi]
  simp only [h, measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

variable {ν : Measure T} {k : T → ℝ} {η : ℕ → Measure B} {z : B}
    {ρ : Measure D} [IsProbabilityMeasure ρ]

/-- Changing the origin of the mass comparison leaves the entire pair
analysis and the zero-incidence condition unchanged. -/
def Incidence.shift {mass α : ℝ} (I : Incidence ν k η z ρ mass α) (c : ℝ) :
    Incidence ν k η z ρ (mass - c) (α - c) where
  sliceMass := fun b => I.sliceMass b - c
  mass_eq := by
    rw [integral_sub I.mass_int (integrable_const c), integral_const]
    simpa using congrArg (fun x => x - c) I.mass_eq
  mass_int := I.mass_int.sub (integrable_const c)
  cap := I.cap.mono fun _ h hz => sub_le_sub_right (h hz) c
  cutoff := I.cutoff
  measurable := I.measurable
  exhaust := I.exhaust
  integrable := I.integrable
  F := I.F
  continuous := I.continuous
  nonneg := I.nonneg
  finite := I.finite
  inversion := I.inversion
  slicePairs := I.slicePairs
  diagonal_eq := I.diagonal_eq
  pairs_int := I.pairs_int
  pairs_nonneg := I.pairs_nonneg

/-- An incidence bound on the marked mass relative to the limiting
unmarked integral gives the desired finite weighted ratio directly. -/
theorem weighted_proportion {L : Lists Y V} {R : V → V → Prop} {α δ : ℝ}
    {μ : ProbabilityMeasure Y}
    {K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    (E : Estimates Prod.fst ν K (selections L R) μ)
    (η : ℕ → Measure B) [∀ n, IsFiniteMeasure (η n)] (z : B)
    (ρ : Measure D) [IsProbabilityMeasure ρ] (g : BoundedContinuousFunction Y ℝ)
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    (hI : ∀ Q : ProbabilityMeasure (Y × Bool), Q.map Prod.fst = μ →
      Integrable (pair K Q) ν → Nonempty (Incidence ν (pair K Q) η z ρ (score (centered g 0) Q) (α * score g μ)))
    (hg : 0 < score g μ) (hδ : α < δ) :
    ∃ j r, ∀ s : Finset (Fin (L.size j r + 1)),
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k → R (L.vector j r i) (L.vector j r k)) →
      ∑ i ∈ s, g (L.point j r i) < δ * ∑ i, g (L.point j r i) := by
  have hi (Q : ProbabilityMeasure (Y × Bool)) (hQ : Q.map Prod.fst = μ) (hK : Integrable (pair K Q) ν) :
      Nonempty (Incidence ν (pair K Q) η z ρ (score (centered g δ) Q)
        (α * score g μ - δ * score g μ)) := by
    rw [score_centered, hQ]
    exact (hI Q hQ hK).map (fun I => I.shift _)
  have exists_bound : ∃ j r, ∀ P, selections L R j r P → score (centered g δ) P < 0 := by
    by_contra! hf
    obtain ⟨P, hp, hm, hiP, hz⟩ := E.extract_integrable hf
    obtain ⟨I⟩ := hi P hp hiP
    exact (sub_neg.mpr (mul_lt_mul_of_pos_right hδ hg)).not_ge
      (hm.trans (I.bound hlocal hz))
  obtain ⟨j, r, h⟩ := exists_bound
  refine ⟨j, r, fun s hs => ?_⟩
  have hb := h _ ⟨s, hs, rfl⟩
  rw [score_centered_sample] at hb
  exact sub_neg.mp (neg_of_mul_neg_right hb (by positivity))

end FiniteBorsuk.Transfer

namespace FiniteBorsuk.MatrixModel

open FiniteBorsuk.Transfer

attribute [local instance] boolMetric

variable {Y B T D : Type*} [MetricSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]

/-- The analytic inputs at one stage imply the finite Gaussian sample
condition of the growth theorem. The Gaussian estimate is applied to
zero-incidence slices, and the estimates concern all marked sublists. -/
theorem stage_from_estimates {q t J : ℕ} {c : ℝ}
    {A : Fin J → Mat (rows q t) (rows q t)}
    (hM : (kernelMatrix A).PosSemidef)
    (hI : (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range A))
    (hr : (kernelMatrix A).rank ≤ rankBase q ^ t)
    (L : Lists Y (Mat (rows q t) (cols q t)))
    (hX : ∀ j r i, L.vector j r i ≠ 0)
    (g : BoundedContinuousFunction Y ℝ)
    (hg : ∀ j r i, g (L.point j r i) = gaussian (L.vector j r i))
    {ν : Measure T} {μ : ProbabilityMeasure Y}
    {K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    (E : Estimates Prod.fst ν K (selections L (fun X Y => ¬ Forbidden A X Y)) μ)
    (η : ℕ → Measure B) [∀ n, IsFiniteMeasure (η n)] (z : B)
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ (η n).real U)
    (hpos : 0 < score g μ)
    (hslice : ∀ Q : ProbabilityMeasure (Y × Bool), Q.map Prod.fst = μ →
      Integrable (pair K Q) ν → Nonempty (Incidence ν (pair K Q) η z ρ (score (centered g 0) Q)
        (2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) * score g μ))) :
    Stage q t c := by
  refine ⟨J, A, hM, hI, hr, ?_⟩
  intro ε hε
  obtain ⟨j, r, h⟩ := weighted_proportion E η z ρ g hlocal hslice hpos
    (lt_add_of_pos_right _ hε)
  refine ⟨L.size j r + 1, Nat.succ_pos _, L.vector j r, hX j r, ?_⟩
  intro s hs
  have hb := h s (fun i hi k hk _ => hs i hi k hk)
  simp only [hg] at hb
  exact hb.le

end FiniteBorsuk.MatrixModel
