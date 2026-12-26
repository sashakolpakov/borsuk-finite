module

public import FiniteBorsuk.MatrixState

/-!
# Matrix samples in arbitrary real boxes

Run the grid and the character analysis in the unit cube. To represent
a domain in [-R,R] in each coordinate, send every sampled matrix X to RX
and evaluate the Gaussian at RX. The incidence equations are homogeneous,
so the same dissection and both majorants apply without any change.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot

attribute [local instance] boolMetric

variable {k ℓ h : ℕ}

theorem pairing_scaled (R : ℝ) (T : Mat k k) (X Y : Mat k ℓ) :
    pairing T (R • X) (R • Y) = R^2 * pairing T X Y := by
  simp only [pairing_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def rescale {Y : Type*} (R : ℝ) (L : Lists Y (Mat k ℓ)) : Lists Y (Mat k ℓ) where
  size := L.size
  point := L.point
  vector j r i := R • L.vector j r i

section Scale

variable {Y J : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : J → Mat k k} {L : Lists Y (Mat k ℓ)} {m : ProbabilityMeasure Y}
    {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {minor : ℕ → Spectrum h → ℝ} {major : Spectrum h → ℝ}

def scaledArcs (R : ℝ)
    (F : ArcData h L (fun X Y => ¬ Forbidden B X Y) (spectral h) m K minor major) :
    ArcData h (rescale R L) (fun X Y => ¬ Forbidden B X Y) (spectral h) m K minor major where
  level := F.level
  riemann := F.riemann
  congruence := F.congruence
  form := F.form
  detects := by
    intro j r i i' hn
    apply F.detects
    intro he
    apply hn
    intro a
    dsimp only [rescale]
    rw [pairing_scaled, he a, mul_zero]
  factor := F.factor
  mask := F.mask
  fixed := F.fixed
  dissection := F.dissection
  minor_bound := F.minor_bound
  major_bound := F.major_bound

end Scale

namespace Mesh

attribute [local instance] stateMetric stateMeas

def boxWeight (R : ℝ) (k ℓ : ℕ) : BoundedContinuousFunction (State k ℓ) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => gaussian (R • realMatrix x), by
    simp only [gaussian, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply,
      realMatrix, Coding.matrix, observe]
    fun_prop⟩

theorem boxWeight_pos (R : ℝ) (x : State k ℓ) : 0 < boxWeight R k ℓ x := Real.exp_pos _

theorem boxScore_pos (R : ℝ) (m : ProbabilityMeasure (State k ℓ)) :
    0 < score (boxWeight R k ℓ) m := by
  have hi : Integrable (fun x => boxWeight R k ℓ x) (m : Measure (State k ℓ)) :=
    Integrable.of_bound (boxWeight R k ℓ).continuous.aestronglyMeasurable ‖boxWeight R k ℓ‖
      (Eventually.of_forall fun x => (boxWeight R k ℓ).norm_coe_le_norm x)
  exact integral_exp_pos
    (f := fun x => -pairing 1 (R • realMatrix x) (R • realMatrix x) / 2) hi

theorem boxWeight_grid (R : ℝ) (A : Domain k ℓ) (j r : ℕ)
    (i : Fin (((coding A).lists).size j r + 1)) :
    boxWeight R k ℓ ((coding A).lists.point j r i) =
      gaussian ((rescale R (coding A).lists).vector j r i) := by
  change Fin ((A.sampleSet j r).card - 1 + 1) at i
  change gaussian (R • realMatrix (encode (vertex (A.index j r i).val)
      (raw (A.index j r i).val))) = gaussian (R • (A.grid j r).vector i)
  rw [realMatrix_encode (Coding.inside j r i), Coding.grid_matrix]

variable {X : Type*} [MeasurableSpace X]
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]

/-- The finite stage in a box of arbitrary positive radius. The real
coordinate in the kernel and the incidence formula is X/R. The weight
and the finite sample use the original matrix X. -/
theorem stage_from_box {q t J D : ℕ} {c C R : ℝ} (hR : 0 < R)
    {B : Fin J → Mat (rows q t) (rows q t)} {M : Equations (rows q t) h}
    (hM : (kernelMatrix B).PosSemidef)
    (hI : (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range B))
    (hr : (kernelMatrix B).rank ≤ rankBase q ^ t)
    (hh : 0 < h) (hd : h ≤ (q+1)^(2*t))
    (hp : Pivots (realFamily M) D) (hD : 0 < D)
    (hspan : ∀ j, B j ∈ Submodule.span ℝ (Set.range (realFamily M)))
    (A : Domain (rows q t) (cols q t)) (h₀ : 0 ∉ A.region)
    {m : ProbabilityMeasure (State (rows q t) (cols q t))} (hm : (coding A).Matches m)
    {E : Set (Row (cols q t))} {μ : ProbabilityMeasure (Row (cols q t))}
    (hE : MeasurableSet E) (he : volume E ≠ 0) (hf : volume E ≠ ⊤)
    (hμ : (μ : Measure (Row (cols q t))) = (volume E)⁻¹ • volume.restrict E)
    (hC : 0 ≤ C) (Z : Rectangles A (cols q t - 2*rows q t) E μ C)
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → State (rows q t) (cols q t)}
    (hπ : MeasurePreserving π (ρ.prod σ) (m : Measure (State (rows q t) (cols q t))))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ a ∂ρ, ∀ F : Set X, MeasurableSet F → κ (F ×ˢ F) = 0 →
      (∫ x in F, boxWeight R _ _ (π (a,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) *
          ∫ x, boxWeight R _ _ (π (a,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Marked (rows q t) (cols q t)),
      P.map Prod.fst = m → Integrable (pair (kernel M (cols q t)) P) (spectral h) → ∀ j,
        (∫ a, ∫ p, density P (π (a.1,p.1)) * density P (π (a.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff h j).indicator (pair (kernel M (cols q t)) P) z ∂spectral h) :
    Stage q t c := by
  obtain ⟨hℓ,hb⟩ := application_dimensions hd
  let F := gridLimits M A hm hE he hf hμ hC Z
  have hn (j r : ℕ) (i) : (rescale R (coding A).lists).vector j r i ≠ 0 :=
    smul_ne_zero hR.ne' ((coding A).nonzero h₀ j r i)
  exact stage_from_slices hM hI hr (rescale R (coding A).lists) hn (boxWeight R _ _)
    (fun y => (boxWeight_pos R y).le) (boxWeight_grid R A) (boxScore_pos R m)
    (scaledArcs R (F.arcs hh hℓ hp hD hspan))
    (fun _ => minor_integrable hh hℓ) (major_integrable (by omega) hb)
    η ρ σ κ hπ hlocal hcap hinv

end Mesh
end FiniteBorsuk.MatrixModel.Pivot
