module

public import FiniteBorsuk.RealCenters
public import FiniteBorsuk.RealMixed
public import FiniteBorsuk.RealSharpMinor
public import FiniteBorsuk.SamplePair
public import FiniteBorsuk.ArcTransfer
public import FiniteBorsuk.RealSharpGrid

/-!
# Real samples and the first limit in general dimension

The points at each stage form a sublist of an integer box with no
repeated integer vector. The finite pointwise phase identity is stated
on the two marked vertices before integration. The lower bound on the
size of the list can depend on the congruence level. No uniform bounds
on arbitrary marked sublists or identities for independent lists are
assumed at the finite stage.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] boolMetric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

abbrev Param := GlobalFrequency × ℝ
abbrev Kernels (Y : Type*) [MetricSpace Y] :=
  Param → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ

def position (N : ℕ) (z : Param) := RealTransfer.Arc.point N (centerEquiv z.1).val z.2

private theorem dot_pos {x : IV d} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  unfold dot
  simp_rw [← sq]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi'⟩

structure Boxes (L : Lists Y (IV d)) (K : Kernels Y) (μ : ProbabilityMeasure Y) where
  N : ℕ → ℕ → ℕ
  pos : ∀ j r, 0 < N j r
  grows : ∀ j, Tendsto (N j) atTop atTop
  S : ℕ → ℕ → Finset ℤ
  box : ∀ j r i, i ∈ S j r → |(i : ℝ)| ≤ N j r
  grid : ∀ j r, Fin (L.size j r + 1) ↪ (Fin d → S j r)
  detects : ∀ j r i k, dot (L.vector j r i) (L.vector j r k) ≠ 0 →
    (∑ l, (grid j r i l : ℤ) * (grid j r k l : ℤ) : ℤ) ≠ 0
  c : ℝ
  hc : 0 ≤ c
  B : ℕ → ℝ
  hB : ∀ j, 0 ≤ B j
  size : ∀ j r, c * (N j r : ℝ)^d / (L.size j r + 1 : ℕ) ≤ B j
  entries : ∀ j r z i k (b b' : Bool),
    K z ((L.point j r i, b), (L.point j r k, b')) =
      if b = true ∧ b' = true then c^2 *
        (Sampling.phase (position (N j r) z) (grid j r i) (grid j r k)).re else 0
  level : ℕ → ProbabilityMeasure Y
  riemann : ∀ j, Tendsto (fullList L j) atTop (𝓝 (level j))
  congruence : Tendsto level atTop (𝓝 μ)
  D : ℝ
  major : ∀ ν, (ν = μ ∨ ∃ j, ν = level j) →
    ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = ν →
      AEStronglyMeasurable (pair K P) (Measure.count.prod volume) ∧
        (∀ᵐ z ∂Measure.count.prod volume, ‖pair K P z‖ ≤ mixedBound D z)

variable {L : Lists Y (IV d)} {K : Kernels Y} {μ : ProbabilityMeasure Y} (H : Boxes L K μ)
include H

theorem Boxes.finite_sum (j r : ℕ) (s : Finset (Fin (L.size j r + 1))) (z : Param) :
    pair K (sample (L.point j r) s) z =
    (Arc.boxSum (H.N j r) (Arc.boxWeights (H.grid j r) s (H.N j r) H.c)
      (position (H.N j r) z)).re := by
  rw [Arc.boxWeights_sum _ _ _ _ (H.pos j r)]
  exact pair_selected K (L.point j r) s z _ (H.entries j r z)

theorem Boxes.measurable (j r : ℕ) (s : Finset (Fin (L.size j r + 1))) :
    Measurable (fun z => arcMask (H.N j r) z * pair K (sample (L.point j r) s) z) := by
  refine (arcMask_measurable_helper _).mul ?_
  rw [show pair K (sample (L.point j r) s) =
    fun z => (Arc.boxSum (H.N j r) (Arc.boxWeights (H.grid j r) s (H.N j r) H.c)
      (position (H.N j r) z)).re from funext (H.finite_sum j r s)]
  apply measurable_from_prod_countable_right
  intro χ
  change Measurable fun t : ℝ =>
    (Arc.boxSum (H.N j r) (Arc.boxWeights (H.grid j r) s (H.N j r) H.c)
      ((↑(centerEquiv χ).val : ℝ) + t / (H.N j r : ℝ)^2)).re
  exact (Complex.continuous_re.comp ((Arc.boxSum_continuous (H.N j r)
    (Arc.boxWeights (H.grid j r) s (H.N j r) H.c)).comp
    (continuous_const.add (continuous_id.div_const _)))).measurable

omit [CompactSpace Y] in
theorem Boxes.last_integrable (P : ProbabilityMeasure (Y × Bool)) (hP : P.map Prod.fst = μ) :
    Integrable (pair K P) (Measure.count.prod volume) := by
  obtain ⟨hm, hb⟩ := H.major μ (.inl rfl) P hP
  exact (mixedBound_integrable H.D).mono' hm hb

omit H in
private theorem dissection_zero {S : Finset ℤ} {N : ℕ} (hN : 0 < N)
    (v : (Fin d → S) → ℂ)
    (hne : ∀ x y, v x ≠ 0 → v y ≠ 0 → (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0)
    (k : Param → ℝ) (hk : Integrable k (Measure.count.prod volume))
    (he : ∀ z, k z = arcMask N z * (Arc.boxSum N v (position N z)).re) :
    (∫ z, k z ∂Measure.count.prod volume) = 0 := by
  rw [RealTransfer.Arc.dissection_prod centerEquiv hN (Arc.boxSum_periodic N v)
    (fun _ _ => (Complex.continuous_re.comp (Arc.boxSum_continuous N v)).integrableOn_Icc)
    k hk (fun a t => he (a,t)), Arc.boxSum_integral N v hne, mul_zero]

theorem Boxes.build (hv : ∀ j r i, L.vector j r i ≠ 0) :
    Nonempty (Estimates Prod.fst (Measure.count.prod volume) K
      (selections L (fun x y => dot x y ≠ 0)) μ) := by
  choose C _hC hC using fun j => Arc.boxSum_bound d_ge (H.hB j)
  have hb (j r : ℕ) (s : Finset (Fin (L.size j r + 1))) (z : Param) :
      ‖arcMask (H.N j r) z * pair K (sample (L.point j r) s) z‖ ≤ arcBound (C j) z := by
    rw [H.finite_sum, arcBound, ← center_den]
    exact hC j (H.pos j r) _ (Arc.boxWeights_bound _ _ _ _ (H.hB j) H.hc (H.size j r))
      (H.box j r) (centerEquiv z.1).val z.2
  refine ⟨⟨continuous_fst, fullList L, ?_, H.level, H.riemann, H.congruence,
    (fun j r => arcMask (H.N j r)), ?_, (fun j => arcBound (C j)),
    (fun j => arcBound_integrable _), ?_, ?_, mixedBound H.D, mixedBound_integrable _,
    (fun j => H.major _ (.inr ⟨j, rfl⟩))⟩⟩
  · rintro j r _ ⟨s, _, rfl⟩
    rw [fullList, projection, projection]
  · exact fun j => Eventually.of_forall fun z => (arcMask_tendsto z).comp (H.grows j)
  · rintro j r _ ⟨s, _, rfl⟩
    exact ⟨(H.measurable j r s).aestronglyMeasurable, Eventually.of_forall (hb j r s)⟩
  · rintro j r _ ⟨s, hs, rfl⟩
    refine dissection_zero (H.pos j r) (Arc.boxWeights (H.grid j r) s (H.N j r) H.c)
      (Arc.boxWeights_support _ _ _ _ ?_) _ ((arcBound_integrable (C j)).mono'
        (H.measurable j r s).aestronglyMeasurable (Eventually.of_forall (hb j r s))) ?_
    · intro i hi k hk
      apply H.detects
      by_cases h : i = k
      · subst k
        exact (dot_pos (hv j r i)).ne'
      · exact hs i hi k hk h
    · intro z
      rw [H.finite_sum]

end FiniteBorsuk.RealSharp.System
