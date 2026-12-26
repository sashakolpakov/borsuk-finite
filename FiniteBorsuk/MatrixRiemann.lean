module

public import FiniteBorsuk.MatrixMesh
public import FiniteBorsuk.MatrixStages
public import FiniteBorsuk.RealEquidistribution
public import FiniteBorsuk.RealCounting

/-!
# Weak limits for congruence-filtered integer matrices

At each fixed precision the observed residue vectors take values in
finite sets. A continuous observation retains the real coordinates and
these residue vectors. Nested observations separating the compact state
space suffice to identify probability laws and their weak limits.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Finset ProbabilityTheory
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

attribute [local instance] boolMetric

variable {k ℓ h b : ℕ} {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

abbrev Observation (k ℓ : ℕ) := Space k ℓ × (Axis k ℓ → ℕ)

def visible {j : ℕ} (t : Digits k ℓ j) : Axis k ℓ → ℕ := fun a => (t a).val

/-- Real coordinates together with all finite quotient observations.
The equality for encoded points is required only in the domain. -/
structure Coding (A : Domain k ℓ) (Y : Type*) [MetricSpace Y] where
  point : Space k ℓ → (Axis k ℓ → ℤ) → Y
  observe : ℕ → Y → Observation k ℓ
  continuous : ∀ s, Continuous (observe s)
  nested : ∀ i j, i ≤ j → ∀ x y, observe j x = observe j y → observe i x = observe i y
  separate : ∀ x y, (∀ i, observe i x = observe i y) → x = y
  evaluate : ∀ s x, x ∈ A.region → ∀ a, observe s (point x a) = (x,visible (record s a))

namespace Coding

variable {A : Domain k ℓ} (B : Coding A Y)

def lists : Lists Y (Mat k ℓ) where
  size j r := (A.sampleSet j r).card - 1
  point j r i := B.point (vertex (A.index j r i).val) (raw (A.index j r i).val)
  vector j r i := (A.grid j r).vector i

theorem inside (j r : ℕ) (i) : vertex (A.index j r i).val ∈ A.region :=
  ((A.mem_lattice le_rfl _).mp (A.index j r i).prop).1

def test {s : ℕ} (f : BoundedContinuousFunction (Observation k ℓ) ℝ)
    (t : Digits k ℓ s) (x : Space k ℓ) := f (x,visible t)

theorem continuous_test {s : ℕ} (f : BoundedContinuousFunction (Observation k ℓ) ℝ)
    (t : Digits k ℓ s) : Continuous (test f t) :=
  f.continuous.comp (continuous_id.prodMk continuous_const)

omit [CompactSpace Y] in
theorem empirical (s : ℕ) (f : BoundedContinuousFunction (Observation k ℓ) ℝ) (j r : ℕ) :
    (∫ y, f y ∂((fullList B.lists j r).map (B.observe s) : Measure (Observation k ℓ))) =
    (∑ x ∈ A.sampleSet j r, test f (record s (raw x)) (vertex x)) / (A.sampleSet j r).card := by
  rw [fullList, projection]
  change (∫ y, f y ∂(((uniformOn Set.univ).map (B.lists.point j r)).map (B.observe s))) = _
  rw [integral_map (B.continuous s).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map (f := fun y : Y => f (B.observe s y))
      (measurable_of_finite (B.lists.point j r)).aemeasurable
      (f.continuous.comp (B.continuous s)).aestronglyMeasurable, System.uniform_sum]
  congr 1
  · refine (Fintype.sum_equiv (A.index j r) _
      (fun x => test f (record s (raw x.val)) (vertex x.val)) ?_).trans ?_
    · intro i
      dsimp only [lists]
      rw [B.evaluate s _ (inside j r i)]
      rfl
    · exact Finset.sum_coe_sort (A.sampleSet j r) (fun x => test f (record s (raw x)) (vertex x))
  · exact congrArg Nat.cast (Nat.sub_add_cancel (A.lattice_pos j r))

def average (A : Domain k ℓ) {s : ℕ} (T : Finset (Digits k ℓ s))
    (f : BoundedContinuousFunction (Observation k ℓ) ℝ) :=
  (∑ t ∈ T, ∫ x in A.region, test f t x) / (T.card * volume.real A.region)

omit [CompactSpace Y] in
theorem average_limit (j s : ℕ) (h : j ≤ s) (f : BoundedContinuousFunction (Observation k ℓ) ℝ) :
    Tendsto (fun r =>
      ∫ y, f y ∂((fullList B.lists j r).map (B.observe s) : Measure (Observation k ℓ))) atTop
      (𝓝 (average A (A.allowed j s) f)) := by
  have hp : 0 < ((A.allowed j s).card : ℝ) :=
    Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have ht := (A.mass_limit j s h (A.seq j) (test f) (continuous_test f)).div
    (A.count_limit j s h (A.seq j)) (mul_pos hp A.positive).ne'
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Pi.div_apply]
  rw [B.empirical, Domain.mass, mul_div_mul_left]
  have hm : 0 < (s.factorial : ℝ) := Nat.cast_pos.mpr (s.factorial_pos)
  have hr : 0 < ((A.seq j).radius r : ℝ) := Nat.cast_pos.mpr ((A.seq j).pos r)
  positivity

theorem exists_level (j : ℕ) : ∃ P : ProbabilityMeasure Y,
    ∀ s, j ≤ s → ∀ f : BoundedContinuousFunction (Observation k ℓ) ℝ,
      (∫ y, f y ∂(P.map (B.observe s) : Measure (Observation k ℓ))) =
        average A (A.allowed j s) f := by
  obtain ⟨P,φ,hφ,hP⟩ := CompactSpace.tendsto_subseq (fullList B.lists j)
  refine ⟨P,fun s hs f => ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP (B.continuous s)
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f)
    ((B.average_limit j s hs f).comp hφ.tendsto_atTop)

def level (j : ℕ) : ProbabilityMeasure Y := (B.exists_level j).choose

theorem level_average {j s : ℕ} (h : j ≤ s)
    (f : BoundedContinuousFunction (Observation k ℓ) ℝ) :
    (∫ y, f y ∂((B.level j).map (B.observe s) : Measure (Observation k ℓ))) =
      average A (A.allowed j s) f :=
  (B.exists_level j).choose_spec s h f

theorem riemann (j : ℕ) :
    Tendsto (fullList B.lists j) atTop (𝓝 (B.level j)) := by
  refine @tendsto_of_levels Y _ _ (fun _ => Observation k ℓ) (fun _ => inferInstance)
    (fun i => B.observe (j+i)) (fun _ => B.continuous _)
    (fun _ _ h => B.nested _ _ (Nat.add_le_add_left h _)) ?_ _ _ (fun _ => inferInstance)
      (fun _ => inferInstance) ℕ atTop (fullList B.lists j) (B.level j) ?_
  · intro x y h
    exact B.separate x y fun i => B.nested i (j+i) (Nat.le_add_left _ _) x y (h i)
  · intro i
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [B.level_average (Nat.le_add_right j i)]
    exact B.average_limit j (j+i) (Nat.le_add_right j i) f

def Matches (m : ProbabilityMeasure Y) : Prop :=
  ∀ j, ∀ f : BoundedContinuousFunction (Observation k ℓ) ℝ,
    (∫ y, f y ∂(m.map (B.observe j) : Measure (Observation k ℓ))) = average A (A.residues j) f

theorem congruence {m : ProbabilityMeasure Y} (hm : B.Matches m) :
    Tendsto B.level atTop (𝓝 m) := by
  refine @tendsto_of_matching_levels Y _ _ (fun _ => Observation k ℓ) (fun _ => inferInstance)
    B.observe B.continuous B.nested B.separate _ _ (fun _ => inferInstance)
      (fun _ => inferInstance) ℕ atTop B.level m id tendsto_id ?_
  refine Eventually.of_forall fun j => ?_
  change (B.level j).map (B.observe j) = m.map (B.observe j)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [B.level_average le_rfl, A.allowed_self, hm j]


def matrix (x : Space k ℓ) : Mat k ℓ := Matrix.of fun i j => x (i,j)

theorem grid_matrix (j r : ℕ) (i) :
    (A.grid j r).vector i = matrix (vertex (A.index j r i).val) := by
  ext a b
  exact A.grid_vertex j r i a b

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem nonzero (h₀ : 0 ∉ A.region) (j r : ℕ) (i) : B.lists.vector j r i ≠ 0 := by
  change Fin ((A.sampleSet j r).card - 1 + 1) at i
  change (A.grid j r).vector i ≠ 0
  rw [grid_matrix]
  intro he
  have hz : vertex (A.index j r i).val = 0 := by
    funext p
    exact congrArg (fun M : Mat k ℓ => M p.1 p.2) he
  exact h₀ (hz ▸ inside j r i)

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem gaussian_weight {g : BoundedContinuousFunction Y ℝ}
    (hg : ∀ y, g y = gaussian (matrix (B.observe 0 y).1)) (j r : ℕ) (i) :
    g (B.lists.point j r i) = gaussian (B.lists.vector j r i) := by
  change Fin ((A.sampleSet j r).card - 1 + 1) at i
  dsimp only [lists]
  rw [hg, B.evaluate 0 _ (inside j r i), grid_matrix]

def gram (q : ℕ) (u v : Axis k ℓ → ℤ) : ModSq k q :=
  Matrix.of fun r s => ∑ t, (u (r,t) : ZMod q) * (v (s,t) : ZMod q)

variable {M : Equations k h} {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure (Row ℓ)} {C : ℝ}

/-- Formula for the mixed character on integer arithmetic arguments. -/
def Represents (F : LevelLaws M b (μ : Measure (Row ℓ)) C B.level K) : Prop :=
  ∀ z : Spectrum h, ∀ q : ℕ, ∀ [NeZero q], q = commonDen z.1 →
    ∀ x ∈ A.region, ∀ y ∈ A.region, ∀ u v,
      F.W z (B.point x u, B.point y v) =
        wave (pairing (pencil (realFamily M) z.2) (matrix x) (matrix y)) *
          arithmeticPhase M z.1 (gram q u v)

theorem compatible (F : LevelLaws M b (μ : Measure (Row ℓ)) C B.level K)
    (he : B.Represents F) (j r : ℕ) : (A.grid j r).Compatible M K (B.lists.point j r) := by
  intro z i i' b c
  let : NeZero (commonDen z.1) := ⟨(commonDen_pos _).ne'⟩
  rw [F.marked]
  dsimp only [lists, Grid.mixed]
  rw [he z (commonDen z.1) rfl _ (inside j r i) _ (inside j r i'),
    ← (A.grid j r).phase M z.1 (q := commonDen z.1) rfl, grid_matrix, grid_matrix]
  rfl

/-- All first-limit data and both weak limits for the canonical lattice.
It remains to identify the arithmetic laws by their finite observations
and give the rectangular coordinates for these laws. -/
def limits {m : ProbabilityMeasure Y} (hm : B.Matches m)
    {E : Set (Row ℓ)} (hE : MeasurableSet E) (hp : volume E ≠ 0) (hf : volume E ≠ ⊤)
    (hμ : (μ : Measure (Row ℓ)) = (volume E)⁻¹ • volume.restrict E) (hC : 0 ≤ C)
    (F : LevelLaws M b (μ : Measure (Row ℓ)) C B.level K) (he : B.Represents F) :
    GridLimits M b B.lists m K where
  grid := A.grid
  vector _ _ _ := rfl
  radius j := (A.seq j).limit
  R := 1
  nonneg := zero_le_one
  box := A.grid_bound
  B := A.sizeBound
  size j r := by
    dsimp only [lists, Domain.grid]
    rw [Nat.sub_add_cancel (A.lattice_pos j r)]
    exact A.size j r
  compatible := B.compatible F he
  level := B.level
  riemann := B.riemann
  congruence := B.congruence hm
  E := E
  measurable := hE
  positive := hp
  finite := hf
  μ := μ
  normalized := hμ
  C := C
  scale := hC
  laws := F

end Coding
end FiniteBorsuk.MatrixModel.Pivot.Mesh
