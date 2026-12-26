module

public import FiniteBorsuk.MatrixLaw
public import FiniteBorsuk.MatrixArcData

/-!
# Matrix stages from the grid and rectangular coordinates

At the application dimensions both integrability inequalities follow
from the cardinality bound on the generating family. The grid provides
the first-limit Fourier estimates, and the unmarked coordinate maps
provide the second. The remaining inputs are the geometric, convergence
and incidence statements.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot

attribute [local instance] boolMetric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {k ℓ h b D : ℕ}

/-- Geometric data for the two weak limits. The radii and point count
bound are allowed to depend on the congruence precision. -/
structure GridLimits (A : Equations k h) (b : ℕ)
    (L : Lists Y (Mat k ℓ)) (m : ProbabilityMeasure Y)
    (K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ) where
  grid : ∀ j r, Grid k ℓ (L.size j r + 1)
  vector : ∀ j r i, L.vector j r i = (grid j r).vector i
  radius : ∀ j, Tendsto (fun r => (grid j r).radius) atTop atTop
  R : ℝ
  nonneg : 0 ≤ R
  box : ∀ j r, ∀ i ∈ (grid j r).side, |(i : ℝ)| ≤ R * (grid j r).radius
  B : ℕ → ℝ
  size : ∀ j r, ((grid j r).radius : ℝ) ^ (k * ℓ) /
    ((L.size j r + 1 : ℕ) : ℝ) ≤ B j
  compatible : ∀ j r, (grid j r).Compatible A K (L.point j r)
  level : ℕ → ProbabilityMeasure Y
  riemann : ∀ j, Tendsto (fullList L j) atTop (𝓝 (level j))
  congruence : Tendsto level atTop (𝓝 m)
  E : Set (Row ℓ)
  measurable : MeasurableSet E
  positive : volume E ≠ 0
  finite : volume E ≠ ⊤
  μ : ProbabilityMeasure (Row ℓ)
  normalized : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E
  C : ℝ
  scale : 0 ≤ C
  laws : LevelLaws A b (μ : Measure (Row ℓ)) C level K

def GridLimits.arcs {J : Type*} {B : J → Mat k k} {A : Equations k h}
    {L : Lists Y (Mat k ℓ)} {m : ProbabilityMeasure Y}
    {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    (F : GridLimits A b L m K)
    (hh : 0 < h) (hℓ : 4 * h < ℓ)
    (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hspan : ∀ j, B j ∈ Submodule.span ℝ (Set.range (realFamily A))) :
    ArcData h L (fun X Y => ¬ Forbidden B X Y) (spectral h) m K
      (fun j => minor k ℓ D F.R (F.B j)) (major F.E D b F.C) :=
  arcData hh hℓ hp hD hspan L F.grid F.vector F.radius F.nonneg F.box
    F.B F.size F.compatible F.level F.riemann F.congruence
    (F.laws.major_bound hh hp hD F.measurable F.positive F.finite F.normalized F.scale)

/-- Both inequalities hold already for the displayed column count. -/
theorem application_dimensions {q t : ℕ} (hd : h ≤ (q+1)^(2*t)) :
    4*h < cols q t ∧ 2*(h+1) < cols q t - 2*rows q t := by
  have hp : 0 < (q+1)^(2*t) := by positivity
  have hr : rows q t ≤ (q+1)^(2*t) := by
    rw [rows, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) t
  unfold cols
  omega

variable {X : Type*} [MeasurableSpace X]
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

/-- At the application dimensions no dissection, Fourier majorant or
decay assumptions are needed on the sequence of marked laws. -/
theorem stage_from_grids {q t J : ℕ} {c : ℝ}
    {B : Fin J → Mat (rows q t) (rows q t)} {A : Equations (rows q t) h}
    (hM : (kernelMatrix B).PosSemidef)
    (hI : (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range B))
    (hr : (kernelMatrix B).rank ≤ rankBase q ^ t)
    (hh : 0 < h) (hd : h ≤ (q+1)^(2*t))
    (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hspan : ∀ j, B j ∈ Submodule.span ℝ (Set.range (realFamily A)))
    (L : Lists Y (Mat (rows q t) (cols q t)))
    (hX : ∀ j r i, L.vector j r i ≠ 0)
    (g : BoundedContinuousFunction Y ℝ) (hgn : ∀ y, 0 ≤ g y)
    (hg : ∀ j r i, g (L.point j r i) = gaussian (L.vector j r i))
    {m : ProbabilityMeasure Y} (hpos : 0 < score g m)
    {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    (F : GridLimits A (cols q t - 2*rows q t) L m K)
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → Y} (hπ : MeasurePreserving π (ρ.prod σ) (m : Measure Y))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ a ∂ρ, ∀ E : Set X, MeasurableSet E → κ (E ×ˢ E) = 0 →
      (∫ x in E, g (π (a,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) * ∫ x, g (π (a,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = m →
      Integrable (pair K P) (spectral h) → ∀ j,
        (∫ a, ∫ p, density P (π (a.1,p.1)) * density P (π (a.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff h j).indicator (pair K P) z ∂spectral h) :
    Stage q t c := by
  obtain ⟨hℓ,hb⟩ := application_dimensions hd
  exact stage_from_slices hM hI hr L hX g hgn hg hpos (F.arcs hh hℓ hp hD hspan)
    (fun _ => minor_integrable hh hℓ) (major_integrable (by omega) hb)
    η ρ σ κ hπ hlocal hcap hinv

end FiniteBorsuk.MatrixModel.Pivot
