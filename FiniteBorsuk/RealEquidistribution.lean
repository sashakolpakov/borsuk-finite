module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Equidistribution from fixed residue levels

For nested continuous observations separating a compact metric space,
the joint map on probability laws is a closed embedding. Indeed, a
closed set is the decreasing intersection of its saturations at the
finite levels. This determines its mass from the projected laws.

The product versions retain the full real coordinate at every level.
Convergence of each projected law suffices for the lattice limit.
Eventual equality at every fixed level suffices for the congruence limit.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.RealTransfer
open MeasureTheory Filter Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)]
  (p : ∀ n, X → Z n) (hc : ∀ n, Continuous (p n))
  (hn : ∀ i j : ℕ, i ≤ j → ∀ x y, p j x = p j y → p i x = p i y)
  (hs : ∀ x y, (∀ n, p n x = p n y) → x = y)

include hc hn hs in
/-- Reconstruct a closed set from its images, without requiring any
chosen representatives or continuous sections of the quotient maps. -/
theorem closed_eq_iInter_levels {S : Set X} (hS : IsClosed S) :
    S = ⋂ n, (p n) ⁻¹' (p n '' S) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun n => Set.subset_preimage_image _ _) ?_
  intro x hx
  let A (n : ℕ) := S ∩ {y | p n y = p n x}
  have hclosed (n : ℕ) : IsClosed (A n) :=
    hS.inter (isClosed_eq (hc n) continuous_const)
  have hne (n : ℕ) : (A n).Nonempty := by
    obtain ⟨y, hy, he⟩ := Set.mem_iInter.mp hx n
    exact ⟨y, hy, he⟩
  have hdec (n : ℕ) : A (n+1) ⊆ A n :=
    fun y hy => ⟨hy.1, hn n (n+1) (Nat.le_succ n) y x hy.2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hdec hne (hclosed 0).isCompact hclosed
  have he := hs y x fun n => (Set.mem_iInter.mp hy n).2
  exact he ▸ (Set.mem_iInter.mp hy 0).1

variable [MeasurableSpace X] [BorelSpace X]
  [∀ n, MeasurableSpace (Z n)] [∀ n, BorelSpace (Z n)]

include hc hn hs in
theorem probability_eq_of_levels {P Q : ProbabilityMeasure X}
    (h : ∀ n, P.map (p n) = Q.map (p n)) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun S hS => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  change IsClosed S at hS
  let A (n : ℕ) := (p n) ⁻¹' (p n '' S)
  have him (n : ℕ) : MeasurableSet (p n '' S) :=
    (hS.isCompact.image (hc n)).isClosed.measurableSet
  have ha (n : ℕ) : MeasurableSet (A n) := (hc n).measurable (him n)
  have hd : Antitone A := by
    intro i j hij x hx
    obtain ⟨y, hy, he⟩ := hx
    exact ⟨y, hy, hn i j hij y x he⟩
  have ht (R : ProbabilityMeasure X) :
      Tendsto (fun n => (R : Measure X) (A n)) atTop (𝓝 ((R : Measure X) S)) := by
    have hlim := tendsto_measure_iInter_atTop (μ := (R : Measure X))
      (fun n => (ha n).nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
    have he : (⋂ n, A n) = S := (closed_eq_iInter_levels p hc hn hs hS).symm
    rw [he] at hlim
    exact hlim
  have hmass (n : ℕ) : (P : Measure X) (A n) = (Q : Measure X) (A n) := by
    have he := congrArg (fun R : ProbabilityMeasure (Z n) =>
      (R : Measure (Z n)) (p n '' S)) (h n)
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hc n).measurable (him n)]
      using he
  exact tendsto_nhds_unique (ht P) ((ht Q).congr (fun n => (hmass n).symm))

include hc hn hs in
theorem isClosedEmbedding_levels :
    IsClosedEmbedding (fun P : ProbabilityMeasure X => fun n => P.map (p n)) := by
  have hcont : Continuous (fun P : ProbabilityMeasure X => fun n => P.map (p n)) :=
    continuous_pi (fun n => ProbabilityMeasure.continuous_map (hc n))
  exact hcont.isClosedEmbedding fun _ _ h => probability_eq_of_levels p hc hn hs (congrFun h)

variable {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

include hc hn hs in
theorem tendsto_of_levels
    (h : ∀ n, Tendsto (fun i => (P i).map (p n)) l (𝓝 (μ.map (p n)))) :
    Tendsto P l (𝓝 μ) :=
  (isClosedEmbedding_levels p hc hn hs).tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

include hc hn hs in
theorem tendsto_of_eventually_levels (h : ∀ n, ∀ᶠ i in l, (P i).map (p n) = μ.map (p n)) :
    Tendsto P l (𝓝 μ) :=
  tendsto_of_levels p hc hn hs fun n => tendsto_const_nhds.congr' ((h n).mono fun _ he => he.symm)

include hc hn in
/-- Equality of projected laws at a finer precision descends to a
coarser precision even without quotient maps between the targets. -/
theorem eq_of_finer_level {P Q : ProbabilityMeasure X} {i j : ℕ} (hij : i ≤ j)
    (h : P.map (p j) = Q.map (p j)) : P.map (p i) = Q.map (p i) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun S hS => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := Z i), borel_eq_generateFrom_isClosed]
  change IsClosed S at hS
  let B := p i ⁻¹' S
  have hm : MeasurableSet (p j '' B) :=
    ((hS.preimage (hc i)).isCompact.image (hc j)).isClosed.measurableSet
  have he : (p j) ⁻¹' (p j '' B) = B := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨y, hy, hxy⟩
    change p i x ∈ S
    rw [← hn i j hij y x hxy]
    exact hy
  have hmass := congrArg (fun R : ProbabilityMeasure (Z j) => (R : Measure (Z j)) (p j '' B)) h
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hc j).measurable hm, he] at hmass
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hc i).measurable hS.measurableSet]
  exact hmass

include hc hn hs in
/-- Each approximating law need only match the target at its own
precision, provided the precisions tend to infinity. -/
theorem tendsto_of_matching_levels {r : ι → ℕ} (hr : Tendsto r l atTop)
    (h : ∀ᶠ i in l, (P i).map (p (r i)) = μ.map (p (r i))) : Tendsto P l (𝓝 μ) := by
  apply tendsto_of_eventually_levels p hc hn hs
  intro n
  filter_upwards [hr.eventually (eventually_ge_atTop n), h] with i hi he
  exact eq_of_finer_level p hc hn hi he

section Product

variable {D : Type*} [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  {Q : ι → ProbabilityMeasure (D × X)} {ν : ProbabilityMeasure (D × X)}

include hc hn hs in
theorem tendsto_pair_of_levels
    (h : ∀ n, Tendsto (fun i => (Q i).map (fun z => (z.1, p n z.2))) l
      (𝓝 (ν.map (fun z => (z.1, p n z.2))))) : Tendsto Q l (𝓝 ν) := by
  refine tendsto_of_levels (Z := fun n => D × Z n) (fun n z => (z.1, p n z.2))
    (fun n => continuous_fst.prodMk ((hc n).comp continuous_snd)) ?_ ?_ h
  · intro i j hij x y he
    exact Prod.ext (Prod.mk.inj he).1 (hn i j hij _ _ (Prod.mk.inj he).2)
  · intro x y he
    exact Prod.ext (Prod.mk.inj (he 0)).1 (hs _ _ fun n => (Prod.mk.inj (he n)).2)

include hc hn hs in
theorem tendsto_pair_of_eventually_levels
    (h : ∀ n, ∀ᶠ i in l, (Q i).map (fun z => (z.1, p n z.2)) =
      ν.map (fun z => (z.1, p n z.2))) : Tendsto Q l (𝓝 ν) :=
  tendsto_pair_of_levels p hc hn hs fun n =>
    tendsto_const_nhds.congr' ((h n).mono fun _ he => he.symm)

include hc hn hs in
theorem tendsto_pair_of_matching_levels {r : ι → ℕ} (hr : Tendsto r l atTop)
    (h : ∀ᶠ i in l, (Q i).map (fun z => (z.1, p (r i) z.2)) =
      ν.map (fun z => (z.1, p (r i) z.2))) : Tendsto Q l (𝓝 ν) := by
  refine tendsto_of_matching_levels (Z := fun n => D × Z n) (fun n z => (z.1, p n z.2))
    (fun n => continuous_fst.prodMk ((hc n).comp continuous_snd)) ?_ ?_ hr h
  · intro i j hij x y he
    exact Prod.ext (Prod.mk.inj he).1 (hn i j hij _ _ (Prod.mk.inj he).2)
  · intro x y he
    exact Prod.ext (Prod.mk.inj (he 0)).1 (hs _ _ fun n => (Prod.mk.inj (he n)).2)

end Product
end FiniteBorsuk.RealTransfer
