module

public import FiniteBorsuk.Dominated
public import FiniteBorsuk.HurwitzMatching
public import FiniteBorsuk.HurwitzKernel

/-!
# Reduction of the order-five theorem to three analytic estimates

The spectral normalization matters. The real inversion constant is
positive and need not be one. We absorb it into the finite measures
on the parameter group, and relate the resulting coupling to the
ordinary integral over two independent chart samples.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open FiniteBorsuk.RealTransfer (primesThrough)
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open FiniteBorsuk.Hurwitz.Lattice
open scoped Quaternion Classical NNReal
attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric observationMeas

variable (A : System)

abbrev baseMetric : MetricSpace A.Base := by
  let := A.metrizable
  exact TopologicalSpace.metrizableSpaceMetric A.Base

abbrev baseMeas : MeasurableSpace A.Base := borel A.Base

attribute [local instance] baseMetric baseMeas
local instance baseBorel : BorelSpace A.Base := ⟨rfl⟩

def pairEvent (j : ℕ) : Set (A.Base × A.Base) :=
  {b | ∀ p : primesThrough j,
    form (point (Heis.equiv ((A p.val).proj j (b.1 p.val))))
         (point (Heis.equiv ((A p.val).proj j (b.2 p.val)))) = 0}

theorem pairEvent_eq (j : ℕ) :
    A.pairEvent j = {b : A.Base × A.Base | b.1 * b.2⁻¹ ∈ A.event (primesThrough j) j} := by
  ext b
  refine forall_congr' fun p => ?_
  rw [Heis.point_orthogonal_iff ((A p.val).hyp j), Pi.mul_apply, Pi.inv_apply,
    map_mul, map_inv]

variable (c : ℝ≥0)

def scaled (j : ℕ) : Measure A.Base := c • A.η j

instance scaled_finite (j : ℕ) : IsFiniteMeasure (A.scaled c j) := by
  unfold scaled
  infer_instance

theorem scaled_local (hc : 0 < c) (U : Set A.Base) (hU : IsOpen U) (h0 : 1 ∈ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, d ≤ (A.scaled c j).real U := by
  obtain ⟨d,hd,he⟩ := A.neighborhood_mass U hU h0
  refine ⟨c * d, by positivity, he.mono fun j hj => ?_⟩
  simpa [scaled, Measure.real] using mul_le_mul_of_nonneg_left hj c.coe_nonneg

theorem coupled (j : ℕ) :
    coupling A.law (A.scaled c j) =
      (c * weight (primesThrough j) j) • (A.law.prod A.law).restrict (A.pairEvent j) := by
  unfold scaled η incidence
  rw [smul_smul, coupling_restrict _ _ (A.event_closed _ _).measurableSet, A.pairEvent_eq]

def product (κ : Measure (S × S)) (P : ProbabilityMeasure Marked) (b : A.Base × A.Base) :=
  ∫ p, density P (A.place (b.1,p.1)) * density P (A.place (b.2,p.2))
    ∂Radial.incidenceLaw κ

/-- Finite-prime and real inversion, stated on independent chart variables. -/
def Inversion (κ : Measure (S × S)) : Prop :=
  ∀ P : ProbabilityMeasure Marked, P.map Prod.fst = A.marginal →
    Integrable (pair kernel P) spectral → ∀ j,
      (∫ t, (cutoff j).indicator (pair kernel P) t ∂spectral) =
        (c * weight (primesThrough j) j : ℝ≥0) *
          ∫ b in A.pairEvent j, A.product κ P b ∂A.law.prod A.law

def Major (M : ℝ) : Prop :=
  ∀ j (P : ProbabilityMeasure Marked), P.map Prod.fst = A.cylinders.level j →
    ∀ᵐ z ∂spectral, ‖pair kernel P z‖ ≤ frequencies.majorant M 5 z

variable (κ : Measure (S × S)) [IsProbabilityMeasure κ]

/-- Only integrable final limits are needed for the inversion step. -/
theorem score_le {α : ℝ} (hc : 0 < c)
    (hcap : ∀ E : Set S, MeasurableSet E → κ (E ×ˢ E) = 0 → angular.real E ≤ α)
    (hinv : A.Inversion c κ)
    (P : ProbabilityMeasure Marked) (hP : P.map Prod.fst = A.marginal)
    (hK : Integrable (pair kernel P) spectral)
    (hz : ∫ t, pair kernel P t ∂spectral = 0) :
    score (Transfer.weight Ambient) P ≤ α := by
  let σ := (polarLaw : Measure (S × ℝ))
  let F := fun z => density P (A.place z)
  have hF : Measurable F := (density_measurable P).comp A.place_measurable
  have hI : Integrable F (A.law.prod σ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro z
    have h : F z ∈ Set.Icc 0 1 := density_bounds P _
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  let f : Mark A.Base ((S × ℝ) × (S × ℝ)) :=
    ⟨fun z => F (z.1,z.2.1), hF.comp (measurable_fst.prodMk measurable_snd.fst),
      fun _ => density_bounds _ _⟩
  let g : Mark A.Base ((S × ℝ) × (S × ℝ)) :=
    ⟨fun z => F (z.1,z.2.2), hF.comp (measurable_fst.prodMk measurable_snd.snd),
      fun _ => density_bounds _ _⟩
  have hp : MeasurePreserving A.place (A.law.prod σ) (P.map Prod.fst : Measure Ambient) :=
    hP.symm ▸ A.place_preserving
  have he (j : ℕ) : (∫ b, A.product κ P b ∂coupling A.law (A.scaled c j)) =
      ∫ t, (cutoff j).indicator (pair kernel P) t ∂spectral := by
    rw [A.coupled, integral_smul_nnreal_measure, hinv P hP hK]
    rfl
  have hd := f.zero_on_slices_of_cutoff g (Radial.incidenceLaw κ) A.law (A.scaled c)
    cutoff cutoff_measurable (Eventually.of_forall eventually_cutoff) hK he
    (A.scaled_local c hc) hz
  rw [pullback_mass P hp]
  change (∫ z, F z ∂A.law.prod σ) ≤ _
  rw [integral_prod F hI]
  have hcst : (∫ _ : A.Base, (α : ℝ) ∂A.law) = α := by simp
  refine le_trans (integral_mono_ae hI.integral_prod_left
    (integrable_const (α : ℝ)) ?_) hcst.le
  filter_upwards [hd] with b hb
  exact density_cap σ (Radial.incidenceLaw κ) (Radial.cap_prod angular κ _ _
      (RealTransfer.System.radii_ac 19 15) hcap)
    (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => density_bounds _ _) hb

open Finite44.Quaternionic in
/-- Every strict upper bound on the angular optimum holds on some
finite list of nonzero integral quaternionic vectors. -/
theorem list_below {M α δ : ℝ} (hc : 0 < c) (hmajor : A.Major M)
    (hcap : ∀ E : Set S, MeasurableSet E → κ (E ×ˢ E) = 0 → angular.real E ≤ α)
    (hinv : A.Inversion c κ) (hδ : α < δ) :
    ∃ j r, (independenceNumber (A.cylinders.lists.vector j r) : ℝ) /
      Fintype.card (Fin (A.cylinders.lists.size j r + 1)) < δ := by
  let L := A.cylinders.lists
  have hv := A.cylinders.nonzero
  have hs : ∀ j r i, Finite44.Quaternionic.form (L.vector j r i) (L.vector j r i) ≠ 0 := by
    intro j r i
    rw [Finite44.Quaternionic.form_self, ← Quaternion.coe_zero, Ne, Quaternion.coe_inj]
    exact (lengthSq_pos (hv j r i)).ne'
  let arcs := A.cylinders.arcs A.matches_marginal hmajor
  let e := arcs.estimates hs (fun j => (both_integrable le_rfl _ M).1)
    (both_integrable le_rfl 1 M).2
  obtain ⟨j,r,h⟩ := e.proportion_of_integrable
    (fun P hP hK hz => (A.score_le c κ hc hcap hinv P hP hK hz).trans_lt hδ)
  let v := L.vector j r
  refine ⟨j,r,?_⟩
  have hn : (Finset.univ.filter (Independent v)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Independent]⟩⟩
  obtain ⟨s,hs,heq⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  have hmax : independenceNumber v = s.card := heq
  rw [hmax,Fintype.card_fin]
  exact h s (Finset.mem_filter.mp hs).2

open Finite44.Quaternionic in
/-- The conditional bound b_fin(44+k) ≥ 52+k for the specified chart lists. -/
theorem five {M : ℝ} (hc : 0 < c) (hmajor : A.Major M)
    (hcap : ∀ E : Set S, MeasurableSet E → κ (E ×ˢ E) = 0 → angular.real E ≤ 5 / 256)
    (hinv : A.Inversion c κ) (k : ℕ) : Augment.Obstruction (44+k) (51+k) := by
  obtain ⟨j,r,h⟩ := A.list_below c κ hc hmajor hcap hinv cap_lt
  exact augment_ratio k _ (A.cylinders.nonzero j r) h

end FiniteBorsuk.Hurwitz.Chart.Local.System
