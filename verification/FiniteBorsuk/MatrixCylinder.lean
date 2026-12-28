module

public import FiniteBorsuk.MatrixResidueLaw

/-!
# From counts in a finite image to a local Haar mass

The finite image can be indexed by additive coordinates, even if
the group itself is noncommutative. A fixed multiplicative factor c
accommodates the normalization of the real incidence measure.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open MeasureTheory Filter Topology
open scoped ENNReal Classical

variable {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

/-- A count at a single quotient level. -/
theorem mass_bound (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    {D : Type*} [Fintype D] [Nonempty D] (f : G → D) (hs : Function.Surjective f)
    (hf : ∀ t, IsOpen {x | f x = t})
    (he : ∀ x y, f x = f y → ∀ z, f (x * z) = f (y * z))
    {U E : Set G} (hu : IsOpen U) (B : Finset D)
    (hB : ∀ x, f x ∈ B → x ∈ U ∩ E)
    {M N : ℕ} (hp : 0 < M) (hcard : Fintype.card D ≤ B.card * N * M)
    {c : ℝ} (hc : 0 < c) :
    c / M ≤ (ENNReal.ofReal (c * N) • ρ.restrict E).real U := by
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  have hfc : Continuous f := by
    apply continuous_def.mpr
    intro s _
    rw [show f ⁻¹' s = ⋃ t ∈ s, {x | f x = t} by ext; simp]
    exact isOpen_iUnion fun t => isOpen_iUnion fun _ => hf t
  let g := (↑B : Set D).indicator (fun _ => (1:ℝ))
  have hi := Pivot.Mesh.integral_reading ρ f hfc he Finset.univ
    (fun t => iff_of_true (Finset.mem_univ t) (hs t)) g
  have hs' : ∑ t ∈ Finset.univ, g t = B.card := by
    simp [g, Set.indicator]
  let W := f ⁻¹' (↑B : Set D)
  have hw : MeasurableSet W := (isOpen_discrete (↑B : Set D) |>.preimage hfc).measurableSet
  have heq : (fun x => g (f x)) = W.indicator (1 : G → ℝ) := by
    ext x
    simp [W,g,Set.indicator]
  rw [heq, integral_indicator_one hw, hs', Finset.card_univ] at hi
  have hle : ρ.real W ≤ ρ.real (U ∩ E) := measureReal_mono (fun x hx => hB x hx)
  rw [hi] at hle
  rw [measureReal_def, Measure.smul_apply, Measure.restrict_apply hu.measurableSet,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ c * N))
  have hc' : (Fintype.card D : ℝ) ≤ B.card * (N:ℝ) * M := by exact_mod_cast hcard
  have hd : 0 < (Fintype.card D : ℝ) := by positivity
  field_simp
  linarith

end FiniteBorsuk.MatrixModel.Split
