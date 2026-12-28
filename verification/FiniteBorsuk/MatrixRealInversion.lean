module

public import FiniteBorsuk.MatrixRectangularInversion
public import FiniteBorsuk.MatrixSplitMass
public import FiniteBorsuk.MatrixSplitEncoder

/-!
# Real incidence on rectangles of the split parameter group

The points are divided by the radius of the grid before taking their
pairings. A real transform identity on this one box implies the same
identity with the arithmetic congruence imposed on the two endpoints.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal NNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Split
attribute [local instance] boolMetric stateMetric stateMeas baseMetric baseMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ b h : ℕ}

/-- The real part of the Fourier kernel for the pairing of X/R and Y/R. -/
def cosine (M : Equations k h) (R : ℝ) (β : Fin h → ℝ)
    (p : Space k ℓ × Space k ℓ) : ℝ :=
  (wave (pairing (pencil (realFamily M) β) (Coding.matrix (R⁻¹ • p.1))
    (Coding.matrix (R⁻¹ • p.2)))).re

theorem cosine_measurable (M : Equations k h) (R : ℝ) (β : Fin h → ℝ) :
    Measurable (cosine (ℓ := ℓ) M R β) := by
  apply Continuous.measurable
  unfold cosine
  simp only [pairing_eq, Matrix.mul_apply, Matrix.transpose_apply, Coding.matrix,
    Matrix.of_apply]
  refine Complex.continuous_re.comp (continuous_wave.comp ?_)
  fun_prop

theorem cosine_bound (M : Equations k h) (R : ℝ) (β : Fin h → ℝ)
    (p : Space k ℓ × Space k ℓ) : ‖cosine M R β p‖ ≤ 1 := by
  rw [cosine, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_wave _).le

def testPairs (M : Equations k h) (b j : ℕ) : Set (Base k b × Base k b) :=
  {a | a.1 * a.2⁻¹ ∈ event M b j}

theorem testPairs_measurable (M : Equations k h) (b j : ℕ) :
    MeasurableSet (testPairs M b j) :=
  (measurable_fst.mul measurable_snd.inv) (measurable_event M b j)

theorem real_restrict (F : Mark (Base k b) (Space k ℓ)) (M : Equations k h)
    {σ : Measure (Space k ℓ)} [IsProbabilityMeasure σ]
    {κ : Measure (Space k ℓ × Space k ℓ)} [IsProbabilityMeasure κ] {R c : ℝ}
    (H : Slices.Inversion σ κ volume (cosine M R) c) (j : ℕ) :
    (∫ β, ∫ a in testPairs M b j, ∫ p, Slices.term F F (cosine M R β) a p
        ∂σ.prod σ ∂(law k b).prod (law k b)) =
      c * ∫ a in testPairs M b j, ∫ p, F.eval (a.1,p.1) * F.eval (a.2,p.2)
        ∂κ ∂(law k b).prod (law k b) := by
  let T : Set (Level k b j) := {x | equations M j.factorial ((2 : ZMod j.factorial) • C x) = 0}
  let window (i : Level k b j) := {x : Level k b j | i * x⁻¹ ∈ T}
  let V (i : Level k b j) := project j ⁻¹' window i
  have hr (i : Level k b j) : MeasurableSet {x | project j x = i} :=
    ((isOpen_discrete {i}).preimage (continuous_project j)).measurableSet
  have hv (i : Level k b j) : MeasurableSet (V i) :=
    ((isOpen_discrete (window i)).preimage (continuous_project (k := k) (b := b) j)).measurableSet
  have he (a : Base k b × Base k b) : a ∈ testPairs M b j ↔ a.2 ∈ V (project j a.1) := by
    have hEq : project j (a.1 * a.2⁻¹) = project j a.1 * (project j a.2)⁻¹ := by
      rw [map_mul, map_inv]
    exact iff_of_eq (congrArg T hEq)
  exact Slices.Inversion.restrict F (law k b) (⇑(project j)) hr V hv H
    (cosine_measurable M R) (cosine_bound M R) (testPairs_measurable M b j) he

theorem incidence_integral (M : Equations k h) (j : ℕ) {c : ℝ} (hc : 0 < c)
    (f : Base k b × Base k b → ℝ) :
    (∫ a, f a ∂coupling (law k b) (incidence M b c j)) =
      ((j.factorial:ℝ)^h) * (c * ∫ a in testPairs M b j, f a ∂(law k b).prod (law k b)) := by
  let e := c * (j.factorial ^ h : ℕ)
  have he : 0 ≤ e := by unfold e; positivity
  change (∫ a, f a ∂coupling (law k b) (e.toNNReal •
    (law k b).restrict (event M b j))) = _
  rw [coupling_restrict (law k b) _ (measurable_event M b j), integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ he]
  change e * (∫ a in testPairs M b j, f a ∂(law k b).prod (law k b)) = _
  unfold e
  rw [Nat.cast_pow]
  ring

end FiniteBorsuk.MatrixModel.Pivot.Mesh
