module

public import FiniteBorsuk.MatrixSlices
public import FiniteBorsuk.MatrixCorrelation

/-!
# A finite stage directly from a real transform

The integrated real kernel is nonnegative. Continuity of its average on
the group yields a diagonal test on almost every slice. No measure on
the incidence manifold is used.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices

namespace FiniteBorsuk.MatrixModel

attribute [local instance] boolMetric
variable {X : Type*} [MeasurableSpace X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G]
    {B : Type*} [MeasurableSpace B] {τ : Measure B} [SFinite τ] {W : B → X × X → ℝ}

open Slices

def direct {d : ℕ} {σ : Measure X} [IsProbabilityMeasure σ]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (H : Control σ τ W) (F : Mark G X) {k : Spectrum d → ℝ}
    (hk : Integrable k (spectral d))
    (hinv : ∀ j, (∫ p, total F σ τ W p ∂coupling ρ (η j)) =
        ∫ z, (cutoff d j).indicator k z ∂spectral d)
    {mass α : ℝ} (m : G → ℝ) (hm : Integrable m ρ) (heq : mass = ∫ b, m b ∂ρ)
    (hcap : ∀ᵐ b ∂ρ, total F σ τ W (b,b) = 0 → m b ≤ α) :
    Transfer.Incidence (spectral d) k η 1 ρ mass α where
  cutoff := cutoff d
  measurable := cutoff_measurable d
  exhaust := Eventually.of_forall eventually_cutoff
  integrable := hk
  F := Slices.correlation (σ := σ) (τ := τ) (W := W) ρ F
  continuous := Control.continuous_correlation ρ F H
  nonneg _ := integral_nonneg fun _ => H.total_nonneg F _
  finite _ := (Control.continuous_correlation ρ F H).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  inversion j := (Control.integral_correlation ρ F H (η j)).trans (hinv j)
  sliceMass := m
  slicePairs b := total F σ τ W (b,b)
  mass_eq := heq
  diagonal_eq := by simp [Slices.correlation]
  mass_int := hm
  pairs_int := Integrable.of_bound
    ((H.total_measurable F).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable _
    (Eventually.of_forall fun _ => H.total_bound F _)
  pairs_nonneg := Eventually.of_forall fun _ => H.total_nonneg F _
  cap := hcap

theorem stage_from_transform {q t J d : ℕ} {c : ℝ}
    {A : Fin J → Mat (rows q t) (rows q t)}
    (hM : (kernelMatrix A).PosSemidef)
    (hI : (1 : Mat (rows q t) (rows q t)) ∈ Submodule.span ℝ (Set.range A))
    (hr : (kernelMatrix A).rank ≤ rankBase q ^ t)
    (L : Lists Y (Mat (rows q t) (cols q t)))
    (hX : ∀ j r i, L.vector j r i ≠ 0)
    (g : BoundedContinuousFunction Y ℝ) (hgn : ∀ y, 0 ≤ g y)
    (hg : ∀ j r i, g (L.point j r i) = gaussian (L.vector j r i))
    {μ : ProbabilityMeasure Y} (hpos : 0 < score g μ)
    {K : Spectrum d → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {minor : ℕ → Spectrum d → ℝ} {major : Spectrum d → ℝ}
    (arcs : ArcData d L (fun X Y => ¬ Forbidden A X Y) (spectral d) μ K minor major)
    (hminor : ∀ j, Integrable (minor j) (spectral d))
    (hmajor : Integrable major (spectral d))
    (η : ℕ → Measure G) [∀ j, IsFiniteMeasure (η j)]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsHaarMeasure]
    (σ : Measure X) [IsProbabilityMeasure σ]
    (H : Control σ τ W)
    {π : G × X → Y} (hπ : MeasurePreserving π (ρ.prod σ) (μ : Measure Y))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ b ∂ρ, ∀ f : X → ℝ, Measurable f → (∀ x, f x ∈ Set.Icc 0 1) →
      scorePair σ τ W f f = 0 → (∫ x, f x * g (π (b,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) * ∫ x, g (π (b,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = μ →
      Integrable (pair K P) (spectral d) → ∀ j,
        (∫ b, scorePair σ τ W (fun x => density P (π (b.1,x)))
          (fun x => density P (π (b.2,x))) ∂coupling ρ (η j)) =
          ∫ z, (cutoff d j).indicator (pair K P) z ∂spectral d) :
    Stage q t c := by
  have e := arcs.estimates (fun j r i => not_forbidden_self hI (hX j r i)) hminor hmajor
  refine stage_from_estimates hM hI hr L hX g hg e η 1 ρ hlocal hpos ?_
  intro P hP hK
  have hformula := hinv P hP hK
  let F := fun z => density P (π z)
  let W := fun z => g (π z)
  let a := 2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t)))
  have hF : Measurable F := (density_measurable P).comp hπ.measurable
  have hW : Measurable W := g.continuous.measurable.comp hπ.measurable
  have hwi : Integrable W (ρ.prod σ) :=
    Integrable.of_bound hW.aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
  have hfi : Integrable (fun z => F z * W z) (ρ.prod σ) := by
    apply hwi.mono' (hF.mul hW).aestronglyMeasurable
    filter_upwards with z
    have hb : F z ∈ Set.Icc 0 1 := density_bounds P _
    have hw : 0 ≤ W z := hgn _
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hw)]
    exact mul_le_of_le_one_left hw hb.2
  let f : Mark G X := ⟨F,hF,fun _ => density_bounds _ _⟩
  let m := fun b => ∫ x, F (b,x) * W (b,x) ∂σ
  let u := fun b => ∫ x, W (b,x) ∂σ
  have hm : Integrable m ρ := hfi.integral_prod_left
  have hu : Integrable u ρ := hwi.integral_prod_left
  have hp : MeasurePreserving π (ρ.prod σ) (P.map Prod.fst : Measure Y) := hP.symm ▸ hπ
  have hs : score (centered g 0) P = ∫ b, m b ∂ρ :=
    (weighted_pullback P g hp).trans (integral_prod _ hfi)
  have ht : score g μ = ∫ b, u b ∂ρ := by
    unfold score
    rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact integral_prod W hwi
  refine ⟨direct ρ η H f hK hformula
    (fun b => m b - a*u b + a * score g μ)
    ((hm.sub (hu.const_mul a)).add (integrable_const _)) ?_ ?_⟩
  · have hdiff : Integrable (fun b => m b - a*u b) ρ := hm.sub (hu.const_mul a)
    rw [integral_add hdiff (integrable_const _),
      integral_sub hm (hu.const_mul a), integral_const_mul, integral_const, hs, ht]
    simp
  · filter_upwards [hcap] with b hb
    intro hz
    have h : m b ≤ a * u b := hb (atIndex f b) (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => density_bounds _ _) hz
    exact add_le_of_nonpos_left (sub_nonpos.mpr h)

end FiniteBorsuk.MatrixModel
