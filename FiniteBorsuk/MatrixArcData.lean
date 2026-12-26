module

public import FiniteBorsuk.MatrixGrid
public import FiniteBorsuk.MatrixDissection

/-!
# Feeding the matrix dissection into weighted transfer

The first-limit bound, the selected-pair identity and the torus
dissection all use the same masks. For a sequence of grids the Riemann
limits, convergence of the levels and the second-limit bound are
separate inputs.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology UnitAddTorus
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

attribute [local instance] boolMetric
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {Y J : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k ℓ n h D : ℕ} {A : Equations k h} {B : J → Mat k k}
    {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}

namespace Grid

variable (G : Grid k ℓ n) [NeZero n] {p : Fin n → Y}

theorem pair_dissection (hK : G.Compatible A K p) (s : Finset (Fin n)) :
    (∫ z, mask G.radius z * pair K (sample p s) z ∂spectral h) =
      ((n : ℝ)⁻¹ ^ 2 * (G.radius : ℝ) ^ (2 * h)) *
        ∫ θ : UnitAddTorus (Fin h), (Torus.exponentialSum (G.form A) s θ).re := by
  have he (z : Spectrum h) :
      mask G.radius z * pair K (sample p s) z =
        (n : ℝ)⁻¹ ^ 2 *
          (mask G.radius z * (Torus.exponentialSum (G.form A) s (arcPoint G.radius z)).re) := by
    rw [G.pair_eq A hK, G.torus_empirical, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_left_comm]
    rfl
  simp_rw [he]
  rw [integral_const_mul, dissection G.positive, mul_assoc]

theorem pair_zero (hK : G.Compatible A K p) (s : Finset (Fin n))
    (hspan : ∀ b, B b ∈ Submodule.span ℝ (Set.range (realFamily A)))
    (hi : ∀ i ∈ s, ∀ j ∈ s, ¬ Forbidden B (G.vector i) (G.vector j)) :
    (∫ z, mask G.radius z * pair K (sample p s) z ∂spectral h) = 0 := by
  rw [G.pair_dissection hK s, Torus.independent_re _ _ (fun i hi' j hj =>
    G.detects A hspan i j (hi i hi' j hj)), mul_zero]

end Grid

/-- The matrix arc data with all first-limit Fourier requirements proved.
The index j specifies congruence precision and r indexes the increasing radii. -/
def arcData (hh : 0 < h) (hℓ : 4 * h < ℓ)
    (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hspan : ∀ b, B b ∈ Submodule.span ℝ (Set.range (realFamily A)))
    (L : Lists Y (Mat k ℓ)) (grid : ∀ j r, Grid k ℓ (L.size j r + 1))
    (hvec : ∀ j r i, L.vector j r i = (grid j r).vector i)
    (hradius : ∀ j, Tendsto (fun r => (grid j r).radius) atTop atTop)
    {R : ℝ} (hR : 0 ≤ R)
    (hbox : ∀ j r, ∀ i ∈ (grid j r).side, |(i : ℝ)| ≤ R * (grid j r).radius)
    (C : ℕ → ℝ) (hsize : ∀ j r,
      ((grid j r).radius : ℝ) ^ (k * ℓ) / ((L.size j r + 1 : ℕ) : ℝ) ≤ C j)
    (hK : ∀ j r, (grid j r).Compatible A K (L.point j r))
    {μ : ProbabilityMeasure Y} (level : ℕ → ProbabilityMeasure Y)
    (hriemann : ∀ j, Tendsto (fullList L j) atTop (𝓝 (level j)))
    (hcongr : Tendsto level atTop (𝓝 μ))
    {major : Spectrum h → ℝ}
    (hmajor : ∀ j (P : ProbabilityMeasure (Y × Bool)), P.map Prod.fst = level j →
      AEStronglyMeasurable (pair K P) (spectral h) ∧
        ∀ᵐ z ∂spectral h, ‖pair K P z‖ ≤ major z) :
    ArcData h L (fun X Y => ¬ Forbidden B X Y) (spectral h) μ K
      (fun j => minor k ℓ D R (C j)) major where
  level := level
  riemann := hriemann
  congruence := hcongr
  form j r := (grid j r).form A
  detects := by
    intro j r i l hi
    rw [hvec, hvec] at hi
    exact (grid j r).detects A hspan i l hi
  factor j r := ((L.size j r + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ((grid j r).radius : ℝ) ^ (2 * h)
  mask j r := Pivot.mask (grid j r).radius
  fixed j := Eventually.of_forall fun z => (mask_tendsto z).comp (hradius j)
  dissection j r s := (grid j r).pair_dissection (hK j r) s
  minor_bound := by
    intro j r s
    have hc : 0 ≤ C j := le_trans (by positivity) (hsize j r)
    dsimp only
    simp_rw [(grid j r).pair_eq A (hK j r)]
    exact ⟨(empirical_measurable _ _ _ _).aestronglyMeasurable, Eventually.of_forall
      (empirical_le_minor hh hℓ hp hD (grid j r).positive hR (hbox j r)
        (grid j r).embed s hc (hsize j r))⟩
  major_bound := hmajor

end FiniteBorsuk.MatrixModel.Pivot
