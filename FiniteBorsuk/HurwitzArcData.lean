module

public import FiniteBorsuk.HurwitzSelected
public import FiniteBorsuk.HurwitzSlices
public import FiniteBorsuk.SamplePair

/-!
# First-limit analytic data for finite subsets of the Lipschitz lattice

The embeddings, the Riemann and congruence limits and the second-limit
bound specify the remaining input to ArcData. All assertions about
the dissection and the first-limit Fourier estimate are derived here.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open scoped Quaternion RealInnerProductSpace Classical

namespace FiniteBorsuk.Hurwitz.Arc

attribute [local instance] boolMetric
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Frequency × Arch → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}

/-- The occupied sites of the lattice, in the same order as the list. -/
structure Grid (m : ℕ) where
  side : Finset ℤ
  radius : ℕ
  large : 5 ≤ radius
  bounded : ∀ k ∈ side, |(k:ℝ)| ≤ radius
  embed : Fin m ↪ (Fin 5 → Fin 4 → side)

namespace Grid
variable {m : ℕ} (G : Grid m)

def lattice (i : Fin m) : Finite44.Quaternionic.Vec := vector (G.embed i)

def mixed (z : Frequency × Arch) (i j : Fin m) : ℂ :=
  let w := Chart.form (G.lattice i) (G.lattice j)
  Complex.exp (2 * (Real.pi:ℂ) * Complex.I *
    (⟪α z.1,w⟫ + ⟪e.symm z.2,((G.radius:ℝ)^2)⁻¹ • w⟫ : ℝ))

/-- Real phase on the divided grid and rational phase on the original lattice. -/
theorem mixed_eq (z : Frequency × Arch) (i j : Fin m) :
    G.mixed z i j =
      UnitAddTorus.mFourier (integerForm G.embed i j) (arcPoint G.radius z) := by
  rw [mixed,integerForm,arcPoint, ← exp_character (form_mem _ _),point_eq,
    inner_add_left,perturbation,map_smul,real_inner_smul_left,real_inner_smul_right]
  rfl

def Compatible (K : Frequency × Arch → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (p : Fin m → Y) : Prop :=
  ∀ z i j (b c : Bool), K z ((p i,b),(p j,c)) =
    if b = true ∧ c = true then (G.mixed z i j).re else 0

variable [NeZero m] {p : Fin m → Y}

theorem pair_eq (hK : G.Compatible K p) (s : Finset (Fin m)) (z : Frequency × Arch) :
    pair K (sample p s) z = selected G.radius m G.embed s z := by
  rw [pair_selected K p s z _ (hK z), selected, Torus.exponentialSum,
    Finset.sum_product, div_eq_mul_inv,← inv_pow,mul_comm]
  simp only [mixed_eq,Complex.re_sum]

theorem pair_dissection (hK : G.Compatible K p) (s : Finset (Fin m)) :
    (∫ z, mask G.radius z * pair K (sample p s) z ∂spectral) =
      ((G.radius:ℝ)^8 / (m:ℝ)^2) * ∫ θ : UnitAddTorus (Fin 4),
        (Torus.exponentialSum (integerForm G.embed) s θ).re := by
  simp_rw [G.pair_eq hK]
  exact selected_dissection le_rfl G.large G.bounded m G.embed G.embed.injective s

theorem pair_zero (hK : G.Compatible K p) (s : Finset (Fin m))
    (hi : ∀ i ∈ s, ∀ j ∈ s, Finite44.Quaternionic.form (G.lattice i) (G.lattice j) ≠ 0) :
    (∫ z, mask G.radius z * pair K (sample p s) z ∂spectral) = 0 := by
  rw [G.pair_dissection hK s,Torus.independent_re _ _ (fun i hi' j hj =>
    detects G.embed i j (hi i hi' j hj)),mul_zero]

end Grid

/-- Discharge every first-limit arc and minor-arc requirement for the rank-five case. -/
def arcData
    (L : Lists Y Finite44.Quaternionic.Vec)
    (grid : ∀ j r, Grid (L.size j r + 1))
    (hvec : ∀ j r i, L.vector j r i = (grid j r).lattice i)
    (hradius : ∀ j, Tendsto (fun r => (grid j r).radius) atTop atTop)
    (C : ℕ → ℝ) (hsize : ∀ j r,
      ((grid j r).radius : ℝ)^20 / ((L.size j r + 1 : ℕ) : ℝ) ≤ C j)
    (hK : ∀ j r, (grid j r).Compatible K (L.point j r))
    {μ : ProbabilityMeasure Y} (level : ℕ → ProbabilityMeasure Y)
    (hriemann : ∀ j, Tendsto (fullList L j) atTop (𝓝 (level j)))
    (hcongr : Tendsto level atTop (𝓝 μ))
    {M : ℝ}
    (hmajor : ∀ j (P : ProbabilityMeasure (Y × Bool)), P.map Prod.fst = level j →
      AEStronglyMeasurable (pair K P) spectral ∧
        ∀ᵐ z ∂spectral, ‖pair K P z‖ ≤ frequencies.majorant M 5 z) :
    ArcData 4 L (fun x y => Finite44.Quaternionic.form x y ≠ 0) spectral μ K
      (fun j => frequencies.minorArcBound (Real.sqrt (minorConstant 5 (C j))) 5)
      (frequencies.majorant M 5) where
  level := level
  riemann := hriemann
  congruence := hcongr
  form j r := integerForm (grid j r).embed
  detects := by
    intro j r i l hi
    rw [hvec,hvec] at hi
    exact detects (grid j r).embed i l hi
  factor j r := ((grid j r).radius:ℝ)^8 / ((L.size j r + 1 : ℕ):ℝ)^2
  mask j r := Arc.mask (grid j r).radius
  fixed j := Eventually.of_forall fun z => (mask_tendsto z.1 z.2).comp (hradius j)
  dissection j r s := (grid j r).pair_dissection (hK j r) s
  minor_bound := by
    intro j r s
    have hc : 0 ≤ C j := le_trans (by positivity) (hsize j r)
    dsimp only
    simp_rw [(grid j r).pair_eq (hK j r)]
    refine ⟨((mask_measurable _).mul (selected_measurable _ _ _ _)).aestronglyMeasurable,
      Eventually.of_forall ?_⟩
    have hn : 0 < (grid j r).radius := lt_of_lt_of_le (by decide) (grid j r).large
    exact selected_bound hn hc (hsize j r) (grid j r).bounded
      (grid j r).embed (grid j r).embed.injective s
  major_bound := hmajor

end FiniteBorsuk.Hurwitz.Arc
