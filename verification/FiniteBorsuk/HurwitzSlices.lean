module

public import FiniteBorsuk.GroupSlices
public import FiniteBorsuk.HurwitzApplication
public import Mathlib.Data.Nat.Factorization.Basic
public import FiniteBorsuk.Selection

/-!
# Order five from a positive inversion formula on group slices

The finite cutoff uses the same product of prime powers as in the real
calculation. The two marks are the density of the same selected law
evaluated at the endpoints. The cap hypothesis concerns measurable
subsets of the Archimedean space with zero incidence.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open Finite44.Quaternionic

namespace FiniteBorsuk.Hurwitz

attribute [local instance] boolMetric

def modulus (j : ℕ) := ∏ p ∈ (Finset.range (j+1)).filter Nat.Prime, p ^ j

/-- Retain just the characters killed by the j-th modulus. -/
def cutoff (j : ℕ) : Set (Frequency × Arch) :=
  {z | addOrderOf z.1.val ∣ modulus j}

theorem cutoff_measurable (j : ℕ) : MeasurableSet (cutoff j) :=
  measurable_fst (show MeasurableSet
    {θ : Frequency | addOrderOf θ.val ∣ modulus j} from trivial)

theorem eventually_cutoff (z : Frequency × Arch) : ∀ᶠ j in atTop, z ∈ cutoff j := by
  filter_upwards [eventually_ge_atTop (addOrderOf z.1.val)] with j hj
  change addOrderOf z.1.val ∣ ∏ p ∈ (Finset.range (j+1)).filter Nat.Prime, p ^ j
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hle := (Nat.le_of_dvd z.1.finite hpk).trans hj
  have hm : p ∈ (Finset.range (j+1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_self_pow hk p).trans hle)), hp⟩
  have hkj : k ≤ j :=
    (Nat.lt_two_pow_self (n := k)).le.trans ((Nat.pow_le_pow_left hp.two_le k).trans hle)
  exact (pow_dvd_pow p hkj).trans (Finset.dvd_prod_of_mem (fun r => r ^ j) hm)

variable {X : Type*} [MeasurableSpace X]

/-- A measurable-set cap also bounds any density with zero pair integral. -/
theorem density_cap (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ] {α : ℝ}
    (hcap : ∀ E : Set X, MeasurableSet E → κ (E ×ˢ E) = 0 → σ.real E ≤ α)
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 1)
    (hz : (∫ p, f p.1 * f p.2 ∂κ) = 0) : ∫ x, f x ∂σ ≤ α := by
  let E := {x | 0 < f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have hi : Integrable (fun p => f p.1 * f p.2) κ := by
    refine Integrable.of_bound ((hm.comp measurable_fst).mul
      (hm.comp measurable_snd)).aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb _).1 (hb _).1)]
    exact (mul_le_of_le_one_left (hb _).1 (hb _).2).trans (hb _).2
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun _ => mul_nonneg (hb _).1 (hb _).1) hi).mp hz
  have hn : κ (E ×ˢ E) = 0 :=
    measure_mono_null (fun _ hp => (mul_pos hp.1 hp.2).ne') (ae_iff.mp hzero)
  have hf : Integrable f σ := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb x).2
  refine le_trans ?_ (hcap E hE hn)
  rw [← integral_indicator_one hE]
  apply integral_mono hf ((integrable_const (1 : ℝ)).indicator hE)
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    exact (hb x).2
  · rw [Set.indicator_of_notMem hx]
    exact le_of_not_gt hx

variable {Y G : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

/-- The remaining analytic hypotheses are pointwise arc estimates and
equidistribution, local positive mass, integrability and positive
inversion on the final marginal, and a measurable-set cap. -/
theorem quaternionic_from_slices
    (L : Lists Y Vec) (hv : ∀ j r i, L.vector j r i ≠ 0)
    {K : Frequency × Arch → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {μ : ProbabilityMeasure Y} {C : ℕ → ℝ} {M : ℝ}
    (arcs : ArcData 4 L (fun x y => form x y ≠ 0) spectral μ K
      (fun j => frequencies.minorArcBound (C j) 5) (frequencies.majorant M 5))
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → Y} (hπ : MeasurePreserving π (ρ.prod σ) (μ : Measure Y))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ (η j).real U)
    (hcap : ∀ E : Set X, MeasurableSet E → κ (E ×ˢ E) = 0 → σ.real E ≤ 5 / 256)
    (hinv : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = μ →
      Integrable (pair K P) spectral ∧ ∀ j,
        (∫ b, ∫ p, density P (π (b.1,p.1)) * density P (π (b.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ t, (cutoff j).indicator (pair K P) t ∂spectral)
    (k : ℕ) : Augment.Obstruction (44+k) (51+k) := by
  refine quaternionic_from_arcs L hv arcs η 1 ρ hlocal ?_ k
  intro P hP
  obtain ⟨hK, hformula⟩ := hinv P hP
  let F := fun z => density P (π z)
  have hF : Measurable F := (density_measurable P).comp hπ.measurable
  have hI : Integrable F (ρ.prod σ) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro z
    have h : F z ∈ Set.Icc 0 1 := density_bounds P _
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  let f : Mark G (X × X) :=
    ⟨fun z => F (z.1,z.2.1), hF.comp (measurable_fst.prodMk measurable_snd.fst),
      fun _ => density_bounds _ _⟩
  let g : Mark G (X × X) :=
    ⟨fun z => F (z.1,z.2.2), hF.comp (measurable_fst.prodMk measurable_snd.snd),
      fun _ => density_bounds _ _⟩
  have hp : MeasurePreserving π (ρ.prod σ) (P.map Prod.fst : Measure Y) := hP.symm ▸ hπ
  refine ⟨f.incidence_data g κ ρ η cutoff cutoff_measurable
    (Eventually.of_forall eventually_cutoff) hK hformula
    (fun b => ∫ x, F (b,x) ∂σ) hI.integral_prod_left
    ((pullback_mass P hp).trans (integral_prod F hI)) ?_⟩
  exact Eventually.of_forall fun b => density_cap σ κ hcap
    (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => density_bounds _ _)

end FiniteBorsuk.Hurwitz
