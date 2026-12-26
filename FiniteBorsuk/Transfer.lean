module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

/-!
# Two weak limits and diagonal concentration

The state space X can carry a mark recording membership of the independent
sublist. Forgetting that mark recovers the law of the full sample, so all
measures are probability measures even when the sublist is small. For the
real and quaternionic papers, the spectral variable T combines the rational
frequency with the Archimedean variable. Use counting measure times volume
and the real part of the exponential kernel. The finite arc partition goes
in the mask. This file proves the limiting implications. In particular it
does not assume that the limiting Fourier sum vanishes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace FiniteBorsuk.Transfer

variable {X Y T : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace T]

def pair (K : T → BoundedContinuousFunction (X × X) ℝ)
    (P : ProbabilityMeasure X) (t : T) : ℝ :=
  ∫ z, K t z ∂(P.prod P : Measure (X × X))

def score (w : BoundedContinuousFunction X ℝ) (P : ProbabilityMeasure X) : ℝ :=
  ∫ x, w x ∂(P : Measure X)

omit [MeasurableSpace T] in
theorem pair_continuous (K : T → BoundedContinuousFunction (X × X) ℝ) (t : T) :
    Continuous fun P => pair K P t :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (K t)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

/-- Pointwise convergence of the masks and weak convergence of the laws
suffice once an integrable bound is available for the masked kernels. -/
theorem pass_integral {ν : Measure T}
    {K : T → BoundedContinuousFunction (X × X) ℝ}
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    {a : ℕ → T → ℝ} {g : T → ℝ}
    (hp : Tendsto P atTop (𝓝 Q)) (ha : ∀ᵐ t ∂ν, Tendsto (fun n => a n t) atTop (𝓝 1))
    (hg : Integrable g ν)
    (hm : ∀ n, AEStronglyMeasurable (fun t => a n t * pair K (P n) t) ν)
    (hb : ∀ n, ∀ᵐ t ∂ν, ‖a n t * pair K (P n) t‖ ≤ g t) :
    Tendsto (fun n => ∫ t, a n t * pair K (P n) t ∂ν) atTop
      (𝓝 (∫ t, pair K Q t ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence g hm hg hb
  filter_upwards [ha] with t ht
  simpa using ht.mul (((pair_continuous K t).tendsto Q).comp hp)

/-- One compactness step. This allows the dominating function to depend
on the fixed congruence precision in the first passage. -/
theorem extract {ν : Measure T} {K : T → BoundedContinuousFunction (X × X) ℝ}
    {π : X → Y} (hπ : Continuous π) {μ : ProbabilityMeasure Y}
    {w : BoundedContinuousFunction X ℝ} {δ : ℝ}
    {P : ℕ → ProbabilityMeasure X} {a : ℕ → T → ℝ} {g : T → ℝ}
    (hμ : Tendsto (fun n => (P n).map π) atTop (𝓝 μ))
    (hw : ∀ n, δ ≤ score w (P n))
    (ha : ∀ᵐ t ∂ν, Tendsto (fun n => a n t) atTop (𝓝 1))
    (hg : Integrable g ν)
    (hm : ∀ n, AEStronglyMeasurable (fun t => a n t * pair K (P n) t) ν)
    (hb : ∀ n, ∀ᵐ t ∂ν, ‖a n t * pair K (P n) t‖ ≤ g t)
    (hz : ∀ n, ∫ t, a n t * pair K (P n) t ∂ν = 0) :
    ∃ Q : ProbabilityMeasure X, Q.map π = μ ∧
      δ ≤ score w Q ∧ ∫ t, pair K Q t ∂ν = 0 := by
  obtain ⟨Q, φ, hφ, hQ⟩ := CompactSpace.tendsto_subseq P
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hπ)
      (hμ.comp hφ.tendsto_atTop)
  · apply ge_of_tendsto ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) w)
    exact Eventually.of_forall fun n => hw (φ n)
  · have H := pass_integral (K := K) (a := a ∘ φ) hQ
      (ha.mono fun _ h => h.comp hφ.tendsto_atTop) hg
      (fun n => hm (φ n)) (fun n => hb (φ n))
    apply tendsto_nhds_unique H
    simp only [Function.comp_apply, hz]
    exact tendsto_const_nhds

/-- The first estimate may deteriorate arbitrarily with j. Only the second
one has to be uniform in j, and only for laws with the correct projection. -/
theorem two_limits {ν : Measure T} {K : T → BoundedContinuousFunction (X × X) ℝ}
    {π : X → Y} (hπ : Continuous π) {μ : ℕ → ProbabilityMeasure Y} {μlim : ProbabilityMeasure Y}
    {w : BoundedContinuousFunction X ℝ} {δ : ℝ}
    {P : ℕ → ℕ → ProbabilityMeasure X} {a : ℕ → ℕ → T → ℝ}
    {g : ℕ → T → ℝ} {G : T → ℝ}
    (hlaw : ∀ j, Tendsto (fun n => (P j n).map π) atTop (𝓝 (μ j)))
    (hw : ∀ j n, δ ≤ score w (P j n))
    (ha : ∀ j, ∀ᵐ t ∂ν, Tendsto (fun n => a j n t) atTop (𝓝 1))
    (hg : ∀ j, Integrable (g j) ν)
    (hm : ∀ j n, AEStronglyMeasurable (fun t => a j n t * pair K (P j n) t) ν)
    (hb : ∀ j n, ∀ᵐ t ∂ν, ‖a j n t * pair K (P j n) t‖ ≤ g j t)
    (hz : ∀ j n, ∫ t, a j n t * pair K (P j n) t ∂ν = 0)
    (hμ : Tendsto μ atTop (𝓝 μlim)) (hG : Integrable G ν)
    (hU : ∀ j (Q : ProbabilityMeasure X), Q.map π = μ j →
      AEStronglyMeasurable (pair K Q) ν ∧ (∀ᵐ t ∂ν, ‖pair K Q t‖ ≤ G t)) :
    ∃ Q : ProbabilityMeasure X, Q.map π = μlim ∧
      δ ≤ score w Q ∧ ∫ t, pair K Q t ∂ν = 0 := by
  choose Q hproj hmass hzero using fun j =>
    extract hπ (hlaw j) (hw j) (ha j) (hg j) (hm j) (hb j) (hz j)
  have hQ : Tendsto (fun j => (Q j).map π) atTop (𝓝 μlim) := by
    simp only [hproj]
    exact hμ
  refine extract (P := Q) (a := fun _ _ => 1) (K := K) hπ hQ hmass
    (Eventually.of_forall fun _ => tendsto_const_nhds) hG ?_ ?_ ?_
  · intro j
    simpa using (hU j (Q j) (hproj j)).1
  · intro j
    simpa using (hU j (Q j) (hproj j)).2
  · intro j
    simpa using hzero j


variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]

/-- If every open neighborhood of z has uniformly positive mass in
the tail, a continuous nonnegative test whose integrals tend to zero
vanishes at z. No weak limit of the arithmetic pair measures is needed. -/
theorem diagonal {z : B} {η : ℕ → Measure B} [∀ n, IsFiniteMeasure (η n)]
    {F : B → ℝ} (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hi : ∀ n, Integrable F (η n))
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    (hz : Tendsto (fun n => ∫ x, F x ∂η n) atTop (𝓝 0)) :
    F z = 0 := by
  by_contra h
  have hp : 0 < F z := lt_of_le_of_ne (hn z) (Ne.symm h)
  let U := F ⁻¹' Ioi (F z / 2)
  have ho : IsOpen U := isOpen_Ioi.preimage hc
  obtain ⟨c, hc', hU⟩ := hlocal U ho (show F z / 2 < F z by linarith)
  have hhalf : 0 < F z / 2 := half_pos hp
  apply (mul_pos hc' hhalf).not_ge
  apply ge_of_tendsto hz
  filter_upwards [hU] with n hcn
  calc
    _ ≤ (η n).real U * (F z / 2) := mul_le_mul_of_nonneg_right hcn hhalf.le
    _ ≤ ∫ x in U, F x ∂η n := setIntegral_ge_of_const_le ho.measurableSet
      (measure_ne_top _ _) (fun x hx => le_of_lt (show F z / 2 < F x from hx))
      (hi n).integrableOn
    _ ≤ ∫ x, F x ∂η n := setIntegral_le_integral (hi n) (Eventually.of_forall hn)

/-- A nonnegative zero-incidence average forces the slice bound almost
everywhere, hence also after averaging over the arithmetic parameter. -/
theorem slice_bound {D : Type*} [MeasurableSpace D]
    {ρ : Measure D} [IsProbabilityMeasure ρ] {m u : D → ℝ} {α : ℝ}
    (hm : Integrable m ρ) (hu : Integrable u ρ) (hn : ∀ᵐ b ∂ρ, 0 ≤ u b)
    (hz : ∫ b, u b ∂ρ = 0)
    (hs : ∀ᵐ b ∂ρ, u b = 0 → m b ≤ α) :
    ∫ b, m b ∂ρ ≤ α := by
  have hu0 := (integral_eq_zero_iff_of_nonneg_ae hn hu).mp hz
  have h : m ≤ᵐ[ρ] fun _ => α := by
    filter_upwards [hu0, hs] with b hb he using he hb
  simpa using integral_mono_ae hm (integrable_const α) h

/-- Cut the limiting Fourier integral down to characters whose order
divides the prescribed modulus. The hypothesis heq is the exact finite
Fourier inversion formula, with all constant factors absorbed in η. -/
theorem cutoff_diagonal {z : B} {η : ℕ → Measure B} [∀ n, IsFiniteMeasure (η n)]
    {F : B → ℝ} (hc : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hi : ∀ n, Integrable F (η n))
    (hlocal : ∀ U : Set B, IsOpen U → z ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (η n).real U)
    {ν : Measure T} {s : ℕ → Set T} (hms : ∀ n, MeasurableSet (s n))
    (hs : ∀ᵐ t ∂ν, ∀ᶠ n in atTop, t ∈ s n)
    {k : T → ℝ} (hk : Integrable k ν) (hz : ∫ t, k t ∂ν = 0)
    (heq : ∀ n, ∫ x, F x ∂η n = ∫ t, (s n).indicator k t ∂ν) :
    F z = 0 := by
  apply diagonal hc hn hi hlocal
  simp_rw [heq]
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun t => ‖k t‖)
    (fun n => hk.aestronglyMeasurable.indicator (hms n)) hk.norm
  · intro n
    filter_upwards with t
    by_cases ht : t ∈ s n <;> simp [ht]
  · filter_upwards [hs] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hnt using (indicator_of_mem hnt k).symm

end FiniteBorsuk.Transfer
