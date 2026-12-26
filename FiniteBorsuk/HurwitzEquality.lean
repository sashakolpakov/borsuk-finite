import FiniteBorsuk.HurwitzOrderFive
import FiniteBorsuk.HurwitzAveraging

/-!
# The exact independence threshold in quaternionic dimension five

The lower estimate works for any nonempty list of nonzero vectors in ℍ⁵,
including repetitions. The approximating lists can be chosen injective
with all twenty coordinates integral. No numerical cap inequality is used.
-/

noncomputable section

open MeasureTheory Set
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open Finite44.Quaternionic
open scoped Quaternion Classical

namespace FiniteBorsuk.Hurwitz
open FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] Chart.Local.primeFact boolMetric residueTopology residueDiscrete

/-- Angular masses of compact, phase-invariant independent sets in the unit sphere. -/
def compactMasses : Set ℝ := {a | ∃ K : Set S, IsCompact K ∧
    (∀ x ∈ K, ∀ r : Frame.Phase, Frame.twist x r ∈ K) ∧
    (∀ x ∈ K, ∀ y ∈ K, Frame.H x y ≠ 0) ∧ a = angular.real K}

/-- Independence ratios for nonempty lists of distinct, nonzero Lipschitz vectors. -/
def integralRatios : Set ℝ := {a | ∃ (n : ℕ) (v : Fin (n+1) → Vec),
    Function.Injective v ∧ (∀ i, v i ≠ 0) ∧ (∀ i j, v i j ∈ L) ∧
    a = (independenceNumber v : ℝ) / (n+1 : ℕ)}

theorem compactMasses_nonempty : compactMasses.Nonempty :=
  ⟨0, ∅, isCompact_empty, by simp, by simp, by simp⟩

theorem optimal_cap : Frame.CapBound (sSup compactMasses) := by
  have hb : BddAbove compactMasses := by
    refine ⟨1, ?_⟩
    rintro a ⟨K, _, _, _, rfl⟩
    simp
  exact fun K hK hp hi => le_csSup hb ⟨K,hK,hp,hi,rfl⟩

/-- Haar averaging bounds the angular optimum using every finite list. -/
theorem mass_le_ratio {n : ℕ} (v : Fin (n+1) → Vec) (hv : ∀ i, v i ≠ 0) :
    sSup compactMasses ≤ (independenceNumber v : ℝ) / (n+1 : ℕ) := by
  apply csSup_le compactMasses_nonempty
  rintro a ⟨K,hK,_,hi,rfl⟩
  exact compact_le_ratio v hv K hK hi

/-- The circle method gives the opposite inequality, up to any strict slack. -/
theorem integral_approximation {δ : ℝ} (h : sSup compactMasses < δ) :
    ∃ r ∈ integralRatios, r < δ := by
  obtain ⟨A⟩ := Chart.Local.exists_system
  obtain ⟨j,r,hb⟩ := A.list_below normalization Frame.orthogonalLaw normalization_pos
    A.major_bound (Frame.cap_of_projective optimal_cap)
    (A.inversion_of_moment _ normalization (A.moment_of_real real_inversion)) h
  rw [Fintype.card_fin] at hb
  refine ⟨_, ⟨_, A.cylinders.lists.vector j r, ?_, A.cylinders.nonzero j r, ?_, rfl⟩, hb⟩
  · intro x y he
    apply (A.cylinders.grid j r).embed.injective
    funext k
    exact latticePoint_injective (congrFun he k)
  · intro i k
    exact latticePoint_mem _

/-- Exact transfer without a numerical estimate for the projective cap. -/
theorem sharp_transfer : sInf integralRatios = sSup compactMasses := by
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact (integral_approximation (lt_add_one (sSup compactMasses))).imp fun _ h => h.1
  · rintro a ⟨n,v,_,hv,_,rfl⟩
    exact mass_le_ratio v hv
  · exact fun _ => integral_approximation

/-- Arbitrary measurable independent subsets of the sphere, with no
phase-saturation requirement. -/
def measurableMasses : Set ℝ := {a | ∃ K : Set S, MeasurableSet K ∧
    (∀ x ∈ K, ∀ y ∈ K, Frame.H x y ≠ 0) ∧ a = angular.real K}

/-- Inner approximation and saturation leave the supremum unchanged. -/
theorem measurable_transfer : sInf integralRatios = sSup measurableMasses := by
  rw [sharp_transfer]
  have hsub : compactMasses ⊆ measurableMasses := by
    rintro a ⟨K,hK,_,hi,rfl⟩
    exact ⟨K,hK.measurableSet,hi,rfl⟩
  have hupper : sSup compactMasses ∈ upperBounds measurableMasses := by
    rintro a ⟨K,hK,hi,rfl⟩
    exact Frame.measurable_cap optimal_cap K hK hi
  exact le_antisymm (csSup_le_csSup ⟨_,hupper⟩ compactMasses_nonempty hsub)
    (csSup_le (compactMasses_nonempty.mono hsub) hupper)

/-- The remaining cap estimate is equivalent to a bound on the purely
discrete optimum. -/
theorem cap_iff_ratio : Frame.ProjectiveCap ↔ sInf integralRatios ≤ 5 / 256 := by
  rw [sharp_transfer]
  constructor
  · intro h
    apply csSup_le compactMasses_nonempty
    rintro a ⟨K,hK,hp,hi,rfl⟩
    exact h K hK hp hi
  · intro h K hK hp hi
    exact (optimal_cap K hK hp hi).trans h

end FiniteBorsuk.Hurwitz
