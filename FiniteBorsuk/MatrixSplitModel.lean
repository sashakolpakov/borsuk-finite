module

public import FiniteBorsuk.MatrixModel
public import FiniteBorsuk.MatrixSplitEncoder
public import FiniteBorsuk.MatrixSplitMass
public import FiniteBorsuk.MatrixProjection

/-!
# The split construction for the matrix lower bound

This supplies the compact group, the coherent residue sets, the finite
marginals, the real domains, the weights and the local incidence mass.
The remaining inputs are the spectral condition, coordinate
representations on the grid and estimates and inversion on the real box.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Signed
open FiniteBorsuk.MatrixModel.Split
attribute [local instance] boolMetric stateMetric stateMeas baseMetric baseMeas

/-- A real box and a coherent split system at all factorial levels. -/
structure SplitGrid (k ℓ : ℕ) where
  D : Layout k ℓ (width k ℓ)
  R : ℝ
  radius : 0 < R
  A : Domain k ℓ
  region : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ
  residues : A.residues = D.residues

theorem split_grid_exists {k ℓ : ℕ} (hk : 0 < k) (hu : 256*k ≤ ℓ) (hd : 8 ∣ ℓ) :
    Nonempty (SplitGrid k ℓ) := by
  let D := layout k ℓ hd (by omega)
  obtain ⟨R,A,hR,_,ha,he⟩ := D.exists_grid hk hu
  exact ⟨⟨D,R,hR,A,he,ha⟩⟩

variable {k ℓ u q t : ℕ}

def SplitGrid.enc (S : SplitGrid k ℓ) := S.D.encoder S.residues

abbrev Parameter (q t : ℕ) :=
  Base (rows q t) (width (rows q t) (cols q t))

def arithmetic (q t : ℕ) : Measure (Parameter q t) :=
  law _ _

def incident {h : ℕ} (A : Equations (rows q t) h) (c : ℝ) (j : ℕ) : Measure (Parameter q t) :=
  incidence A _ c j

/-- These properties must be verified for the indicated matrices and
the actual split grid. Inversion involves only two bounded real functions. -/
structure Identities {hq : 2^u = q+1} {B : BinaryForm u t}
    (T : Presentation q t (generators hq B)) (S : SplitGrid (rows q t) (cols q t)) where
  E : Set (Row (cols q t))
  μ : ProbabilityMeasure (Row (cols q t))
  measurable : MeasurableSet E
  pos : volume E ≠ 0
  finite : volume E ≠ ⊤
  dist : (μ : Measure (Row (cols q t))) = (volume E)⁻¹ • volume.restrict E
  C : ℝ
  cost : 0 ≤ C
  rect : Rectangles S.A (cols q t - 2*rows q t) E μ C
  κ : Measure (Space (rows q t) (cols q t) × Space (rows q t) (cols q t))
  pairProb : IsProbabilityMeasure κ
  ambient : ∃ Γ : Measure (Space (rows q t) (cols q t) × Space (rows q t) (cols q t)),
    IsFiniteMeasure Γ ∧ Gauss.DensityBounds volume Γ (Gauss.realBox (rows q t) (cols q t))
       (Gauss.collision (generators hq B)) ∧
    Γ.restrict (Gauss.realBox (rows q t) (cols q t) ×ˢ Gauss.realBox (rows q t) (cols q t)) ≪ κ
  c : ℝ
  scale : 0 < c
  inversion : Slices.Inversion (Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))
    κ volume (cosine T.M S.R) c

def Identities.model {hq : 2^u = q+1} {B : BinaryForm u t}
    {T : Presentation q t (generators hq B)} {S : SplitGrid (rows q t) (cols q t)}
    (I : Identities T S) (hk : 0 < rows q t) (hℓ : 256*rows q t ≤ cols q t) :
    Model hq B (Parameter q t) where
  T := T
  R := S.R
  radius := S.radius
  A := S.A
  region := S.region
  enc := S.enc
  E := I.E
  μ := I.μ
  measurable := I.measurable
  pos := I.pos
  finite := I.finite
  law := I.dist
  C := I.C
  cost := I.cost
  rect := I.rect
  η := incident T.M I.c
  fin := fun j => incidence_finite T.M _ I.c j
  ρ := arithmetic q t
  prob := law_probability _ _
  haar := law_haar _ _
  κ := I.κ
  pairProb := I.pairProb
  ambient := I.ambient
  localMass := local_mass T.M I.scale
  formula := by
    let K := Gauss.realBox (rows q t) (cols q t)
    have g : Gauss.Geometry (generators hq B) K I.κ :=
      ⟨Gauss.realBox_compact _ _, Gauss.realBox_rows _ _, Gauss.realBox_mass _ _ hk hℓ,
       I.ambient⟩
    let : IsProbabilityMeasure (Gauss.uniform K) := g.probability
    let := I.pairProb
    intro P hp hi j
    exact split_formula S.D S.residues S.R T.M P S.radius S.region I.κ I.scale I.inversion hp hi j

/-- The spectral assertion is separate from the grid identities. -/
theorem asymptotic_from_split (hq : 2^u = q+1) (hp : 1 ≤ q)
    (hsv : ∀ᶠ t : ℕ in atTop, ∃ B : BinaryForm u t,
      Gauss.Spread (generators hq B) (svCount q t))
    (hg : ∀ᶠ t : ℕ in atTop, ∀ B : BinaryForm u t,
      ∀ T : Presentation q t (generators hq B),
      ∀ S : SplitGrid (rows q t) (cols q t), Nonempty (Identities T S)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      NeedsMore d ⌊Real.exp ((d : ℝ) ^ (1 / 2 + δ))⌋₊ := by
  apply asymptotic_of_models hq hp (Parameter q)
  filter_upwards [hsv,hg,Gauss.eventual_row_size hp] with t hs hi hz
  obtain ⟨B,hB⟩ := hs
  obtain ⟨S⟩ := split_grid_exists hz.2.1 hz.1 (show 8 ∣ cols q t from dvd_mul_right _ _)
  obtain ⟨I⟩ := hi B (presentation hq B hp) S
  exact ⟨B,hB,⟨I.model hz.2.1 hz.1⟩⟩

end FiniteBorsuk.MatrixModel.Pivot.Mesh
