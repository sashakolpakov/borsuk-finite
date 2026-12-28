module

public import FiniteBorsuk.Marked

/-!
# Integrability of the final marked limit

The uniform estimate on laws with a prescribed finite-level marginal
passes to any weak limit by continuity at each frequency. Thus the
inversion step only needs to handle integrable pair kernels.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology

namespace FiniteBorsuk.Transfer

variable {X Y T : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T]
  {π : X → Y} {ν : Measure T} {K : T → BoundedContinuousFunction (X × X) ℝ}
  {admissible : ℕ → ℕ → ProbabilityMeasure X → Prop} {target : ProbabilityMeasure Y}

theorem Estimates.extract_integrable (E : Estimates π ν K admissible target)
    {w : BoundedContinuousFunction X ℝ} {δ : ℝ}
    (h : ∀ j n, ∃ P, admissible j n P ∧ δ ≤ score w P) :
    ∃ Q : ProbabilityMeasure X, Q.map π = target ∧ δ ≤ score w Q ∧
      Integrable (pair K Q) ν ∧ ∫ t, pair K Q t ∂ν = 0 := by
  choose P ha hm using h
  have hp : ∀ j, Tendsto (fun n => (P j n).map π) atTop (𝓝 (E.level j)) := by
    intro j
    have he : (fun n => (P j n).map π) = E.full j :=
      funext fun n => E.projection j n _ (ha j n)
    rw [he]
    exact E.riemann j
  choose Q hproj hmass hzero using fun j =>
    extract E.continuous (hp j) (hm j) (E.fixed j) (E.minor_int j)
      (fun n => (E.minor_bound j n _ (ha j n)).1)
      (fun n => (E.minor_bound j n _ (ha j n)).2)
      (fun n => E.count j n _ (ha j n))
  obtain ⟨Z, φ, hφ, hZ⟩ := CompactSpace.tendsto_subseq Q
  have ht (t : T) : Tendsto (fun n => pair K (Q (φ n)) t) atTop (𝓝 (pair K Z t)) :=
    ((pair_continuous K t).tendsto Z).comp hZ
  have hmeas (n : ℕ) := (E.major_bound (φ n) _ (hproj (φ n))).1
  have hbound (n : ℕ) := (E.major_bound (φ n) _ (hproj (φ n))).2
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hZ E.continuous) ?_
    simpa only [Function.comp_def, hproj] using E.congruence.comp hφ.tendsto_atTop
  · apply ge_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hZ) w)
    exact Eventually.of_forall fun n => hmass (φ n)
  · have hlim := aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall ht)
    refine E.major_int.mono' hlim ?_
    filter_upwards [ae_all_iff.mpr hbound] with t hb
    exact le_of_tendsto (ht t).norm (Eventually.of_forall hb)
  · have hz := tendsto_integral_of_dominated_convergence E.major hmeas E.major_int
      hbound (Eventually.of_forall ht)
    apply tendsto_nhds_unique hz
    simp only [hzero]
    exact tendsto_const_nhds

attribute [local instance] boolMetric

variable [CompactSpace Y] {V : Type*} {L : Lists Y V} {R : V → V → Prop}
  {H : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}

theorem Estimates.proportion_of_integrable
    (E : Estimates Prod.fst ν H (selections L R) target) {δ : ℝ}
    (h : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = target →
      Integrable (pair H P) ν → (∫ t, pair H P t ∂ν) = 0 → score (weight Y) P < δ) :
    ∃ j r, ∀ s : Finset (Fin (L.size j r + 1)),
      (∀ i ∈ s, ∀ k ∈ s, i ≠ k → R (L.vector j r i) (L.vector j r k)) →
      (s.card : ℝ) / (L.size j r + 1 : ℕ) < δ := by
  by_contra! hf
  have hc (j r : ℕ) : ∃ P, selections L R j r P ∧ δ ≤ score (weight Y) P := by
    obtain ⟨s, hs, hm⟩ := hf j r
    exact ⟨_, ⟨s, hs, rfl⟩, by rwa [score_sample]⟩
  obtain ⟨P, hp, hm, hi, hz⟩ := E.extract_integrable hc
  exact (h P hp hi hz).not_ge hm

end FiniteBorsuk.Transfer
