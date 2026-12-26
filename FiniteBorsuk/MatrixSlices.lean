module

public import FiniteBorsuk.GroupSlices
public import FiniteBorsuk.MatrixTransfer
public import FiniteBorsuk.ArcTransfer
public import FiniteBorsuk.Selection
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Weighted matrix transfer from the incidence formula

A selected limiting law has a density between zero and one. The
incidence test uses this density at both endpoints. The Gaussian weight
is needed only in the mass computation, where it enters once. The
frequency cutoff imposes divisibility by j! in every coordinate.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices

namespace FiniteBorsuk.MatrixModel

attribute [local instance] boolMetric

abbrev Frequency (d : ℕ) := Fin d → {r : ℚ // 0 ≤ r ∧ r < 1}
abbrev Spectrum (d : ℕ) := Frequency d × (Fin d → ℝ)

def spectral (d : ℕ) : Measure (Spectrum d) := Measure.count.prod volume

def cutoff (d j : ℕ) : Set (Spectrum d) :=
  {z | ∀ i, (z.1 i).val.den ∣ j.factorial}

theorem cutoff_measurable (d j : ℕ) : MeasurableSet (cutoff d j) :=
  measurable_fst (show MeasurableSet {z : Frequency d | ∀ i, (z i).val.den ∣ j.factorial}
    from (Set.to_countable _).measurableSet)

theorem eventually_cutoff {d : ℕ} (z : Spectrum d) : ∀ᶠ j in atTop, z ∈ cutoff d j := by
  change ∀ᶠ j : ℕ in atTop, ∀ i, (z.1 i).val.den ∣ j.factorial
  exact eventually_all.mpr fun i => (eventually_ge_atTop (z.1 i).val.den).mono
    fun _ hj => Nat.dvd_factorial (z.1 i).val.den_pos hj

variable {X : Type*} [MeasurableSpace X]

/-- Pass from an estimate for measurable subsets of zero incidence to a
weighted estimate for a measurable density of zero incidence. -/
theorem weighted_density_cap {σ : Measure X} {κ : Measure (X × X)}
    [IsProbabilityMeasure κ] {α : ℝ}
    {w : X → ℝ} (hw : Integrable w σ) (hwn : ∀ x, 0 ≤ w x)
    (hcap : ∀ E : Set X, MeasurableSet E → κ (E ×ˢ E) = 0 → (∫ x in E, w x ∂σ) ≤ α)
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 1)
    (hz : (∫ p, f p.1 * f p.2 ∂κ) = 0) : ∫ x, f x * w x ∂σ ≤ α := by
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
  have hfw : Integrable (fun x => f x * w x) σ := by
    apply hw.mono' (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (hb _).1 (hwn _))]
    exact mul_le_of_le_one_left (hwn x) (hb _).2
  refine le_trans ?_ (hcap E hE hn)
  rw [← integral_indicator hE]
  apply integral_mono hfw (hw.indicator hE)
  intro x
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    exact mul_le_of_le_one_left (hwn x) (hb _).2
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (hwn x)

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The score is the selected Gaussian mass pulled back to a parameter
space with the prescribed unmarked distribution. -/
theorem weighted_pullback (P : ProbabilityMeasure (Y × Bool))
    (g : BoundedContinuousFunction Y ℝ)
    {σ : Measure X} {π : X → Y} (hp : MeasurePreserving π σ (P.map Prod.fst : Measure Y)) :
    score (centered g 0) P = ∫ x, density P (π x) * g (π x) ∂σ := by
  let E := {p : Y × Bool | p.2 = true}
  have he : MeasurableSet E := measurable_snd (measurableSet_singleton true)
  have h : (fun p => centered g 0 p) = E.indicator (fun p => g p.1) := by
    funext p
    change (if p.2 then (1:ℝ) else 0) * g p.1 - 0 * g p.1 = _
    by_cases hm : p.2 = true <;> simp [E, hm]
  calc
    _ = ∫ y, g y ∂selected P := by
      unfold score selected
      rw [h, integral_indicator he,
        integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
    _ = _ := by
      rw [← density_integral P g, ← hp.map_eq, integral_map (f := fun y => density P y * g y) hp.measurable.aemeasurable
        ((density_measurable P).mul g.continuous.measurable).aestronglyMeasurable]

variable {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [BorelSpace G]

/-- At each slice compare the selected weight with the full weight on
the same slice. The total slice weights need not be constant. -/
theorem stage_from_slices {q t J d : ℕ} {c : ℝ}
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
    (κ : Measure (X × X)) [IsProbabilityMeasure κ]
    {π : G × X → Y} (hπ : MeasurePreserving π (ρ.prod σ) (μ : Measure Y))
    (hlocal : ∀ U : Set G, IsOpen U → 1 ∈ U →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in atTop, a ≤ (η j).real U)
    (hcap : ∀ᵐ b ∂ρ, ∀ E : Set X, MeasurableSet E → κ (E ×ˢ E) = 0 →
      (∫ x in E, g (π (b,x)) ∂σ) ≤
        2 * Real.exp (-(c * ((svCount q t : ℝ) * cols q t))) * ∫ x, g (π (b,x)) ∂σ)
    (hinv : ∀ P : ProbabilityMeasure (Y × Bool), P.map Prod.fst = μ →
      Integrable (pair K P) (spectral d) ∧ ∀ j,
        (∫ b, ∫ p, density P (π (b.1,p.1)) * density P (π (b.2,p.2))
          ∂κ ∂coupling ρ (η j)) =
          ∫ z, (cutoff d j).indicator (pair K P) z ∂spectral d) :
    Stage q t c := by
  have e := arcs.estimates (fun j r i => not_forbidden_self hI (hX j r i)) hminor hmajor
  refine stage_from_estimates hM hI hr L hX g hg e η 1 ρ hlocal hpos ?_
  intro P hP
  obtain ⟨hK, hformula⟩ := hinv P hP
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
  let f : Mark G (X × X) :=
    ⟨fun z => F (z.1,z.2.1), hF.comp (measurable_fst.prodMk measurable_snd.fst),
      fun _ => density_bounds _ _⟩
  let f' : Mark G (X × X) :=
    ⟨fun z => F (z.1,z.2.2), hF.comp (measurable_fst.prodMk measurable_snd.snd),
      fun _ => density_bounds _ _⟩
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
  refine ⟨f.incidence_data f' κ ρ η (cutoff d) (cutoff_measurable d)
    (Eventually.of_forall eventually_cutoff) hK hformula
    (fun b => m b - a*u b + a * score g μ)
    ((hm.sub (hu.const_mul a)).add (integrable_const _)) ?_ ?_⟩
  · have hdiff : Integrable (fun b => m b - a*u b) ρ := hm.sub (hu.const_mul a)
    rw [integral_add hdiff (integrable_const _),
      integral_sub hm (hu.const_mul a), integral_const_mul, integral_const, hs, ht]
    simp
  · filter_upwards [hcap, hwi.prod_right_ae] with b hb hw
    intro hz
    have h : m b ≤ a * u b := weighted_density_cap hw (fun x => hgn _)
      hb (hF.comp (measurable_const.prodMk measurable_id)) (fun _ => density_bounds _ _) hz
    exact add_le_of_nonpos_left (sub_nonpos.mpr h)

end FiniteBorsuk.MatrixModel
