module

public import FiniteBorsuk.MatrixState

/-!
# Uniform finite marginals of a compact group chart

The residues need not carry a group structure. Right invariance
of equality of readings suffices to permute the finite image.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

theorem integral_reading {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (f : G → D) (hf : Continuous f)
    (he : ∀ x y, f x = f y → ∀ z, f (x * z) = f (y * z))
    (S : Finset D) (hs : ∀ t, t ∈ S ↔ ∃ x, f x = t) (g : D → ℝ) :
    (∫ x, g (f x) ∂ρ) = (∑ t ∈ S, g t) / S.card := by
  have hfS (x : G) : f x ∈ S := (hs _).mpr ⟨x, rfl⟩
  have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨f 1,hfS _⟩)
  have hl : ∀ t, ∃ x, t ∈ S → f x = t := by
    intro t
    by_cases h : t ∈ S
    · obtain ⟨x,hx⟩ := (hs _).mp h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose lift hlift using hl
  let q (t : D) (x : G) := g (f (lift t * x))
  have hq (t : D) (_ : t ∈ S) : Integrable (q t) ρ := by
    have hc : Continuous (fun x => g (f x)) := continuous_of_discreteTopology.comp hf
    exact (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi (t : D) : (∫ x, q t x ∂ρ) = (∫ x, g (f x) ∂ρ) :=
    integral_mul_left_eq_self (fun x => g (f x)) (lift t)
  have hsum (x : G) : ∑ t ∈ S, q t x = ∑ t ∈ S, g t := by
    refine Finset.sum_bij (fun t _ => f (lift t * x)) (fun _ _ => hfS _) ?_ ?_ (fun _ _ => rfl)
    · intro t ht u hu heq
      have h := he _ _ heq x⁻¹
      simpa [hlift t ht, hlift u hu] using h
    · intro u hu
      refine ⟨f (lift u * x⁻¹),hfS _,?_⟩
      exact (he _ _ (hlift _ (hfS _)) x).trans (by simp [hlift u hu])
  rw [eq_div_iff (by positivity : (S.card : ℝ) ≠ 0), mul_comm]
  have h := integral_finsetSum _ hq
  simp only [hsum, hi, integral_const, probReal_univ, one_smul, Finset.sum_const,
    nsmul_eq_mul] at h
  exact h.symm

variable {k ℓ : ℕ}

open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨(j.factorial_pos).ne'⟩

/-- Each finite observation has the specified image and congruence fibers. -/
structure Readings (A : Domain k ℓ) (G : Type*) [Group G] [TopologicalSpace G] where
  read : ∀ j, G → Digits k ℓ j
  continuous : ∀ j, Continuous (read j)
  image : ∀ j t, t ∈ A.residues j ↔ ∃ a, read j a = t
  congruent : ∀ j x y, read j x = read j y → ∀ z, read j (x*z) = read j (y*z)

attribute [local instance] stateMetric stateMeas

theorem Readings.matches_grid {A : Domain k ℓ} (D : Readings A G)
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure (Space k ℓ)) [IsProbabilityMeasure σ]
    {R : ℝ} (hu : MeasurePreserving (fun x : Space k ℓ => R⁻¹ • x) σ
      ((volume A.region)⁻¹ • volume.restrict A.region))
    {m : ProbabilityMeasure (State k ℓ)}
    {π : G × Space k ℓ → State k ℓ}
    (hp : MeasurePreserving π (ρ.prod σ) (m : Measure (State k ℓ)))
    (ho : ∀ j a, ∀ᵐ x ∂σ, observe j (π (a,x)) = (R⁻¹ • x, visible (D.read j a))) :
    (coding A).Matches m := by
  intro j f
  change (∫ y, f y ∂(Measure.map (observe j) (m : Measure (State k ℓ)))) = _
  rw [integral_map (observe_continuous j).measurable.aemeasurable
    f.continuous.aestronglyMeasurable, ← hp.map_eq,
    integral_map (f := fun y => f (observe j y)) hp.measurable.aemeasurable
      (f.continuous.comp (observe_continuous j)).aestronglyMeasurable]
  have hix := ((f.continuous.comp (observe_continuous j)).integrable_of_hasCompactSupport
    (μ := (m : Measure (State k ℓ))) (HasCompactSupport.of_compactSpace _))
  rw [integral_prod (fun p => f (observe j (π p))) (hp.integrable_comp_of_integrable hix)]
  let g := fun t : Digits k ℓ j => (volume A.region).toReal⁻¹ *
    (∫ x in A.region, Coding.test f t x)
  have ht (a : G) : (∫ x, f (observe j (π (a,x))) ∂σ) = g (D.read j a) := by
    let t := D.read j a
    calc
      _ = ∫ x, Coding.test f t (R⁻¹ • x) ∂σ := by
        refine integral_congr_ae ?_
        filter_upwards [ho j a] with x hx
        exact congrArg f hx
      _ = _ := by
        rw [← integral_map hu.measurable.aemeasurable
          (Coding.continuous_test f t).aestronglyMeasurable, hu.map_eq, integral_smul_measure,
          ENNReal.toReal_inv, smul_eq_mul]
  simp_rw [ht]
  rw [integral_reading ρ _ (D.continuous j) (D.congruent j) _ (D.image j)]
  unfold g Coding.average
  rw [← Finset.mul_sum, measureReal_def]
  ring

end FiniteBorsuk.MatrixModel.Pivot.Mesh
