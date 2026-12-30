import FiniteBorsuk.RealSharpLaws
import FiniteBorsuk.RealSharpCounting
import FiniteBorsuk.RealSharpMesh
import LeanShadow.CapFunctions

/-!
# General real order with the actual lists, measures, and Fourier kernel

Three analytic statements remain as hypotheses. Each is a predicate on
specified objects. None refers to an independence or coloring bound.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  residueTopology residueDiscrete digitsMetric digitsOpen

def axis (i : Fin d) : Angle :=
  ⟨EuclideanSpace.single i (1 : ℝ), by simp⟩

theorem axes_orthogonal : inner ℝ (axis 0 : Eucl) (axis 1 : Eucl) = 0 := by
  have h : (0 : Fin d) ≠ 1 := by
    intro eq
    have e := congrArg Fin.val eq
    have hd : 1 < d := lt_of_lt_of_le (by decide) d_ge
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hd] at e
    omega
  simp [axis, EuclideanSpace.inner_single_left, h, h.symm]

/-- The squared kernel scale cancels the radial Jacobians and
the angular density at zero.  -/
def height : ℝ := (CapFunctions.sinPrimitive (d-2) Real.pi)⁻¹

theorem height_pos : 0 < height :=
  inv_pos.mpr (CapFunctions.sinPrimitive_pos _ _ Real.pi_pos le_rfl)

def scale : ℝ := Real.sqrt height⁻¹ * (radiusMass (d-1) / radiusMass (d-2))

theorem scale_pos : 0 < scale :=
  mul_pos (Real.sqrt_pos.2 (inv_pos.mpr height_pos)) (div_pos (radiusMass_pos _) (radiusMass_pos _))

theorem scale_cancel :
    scale ^ 2 * height * (radiusMass (d-2) / radiusMass (d-1)) ^ 2 = 1 := by
  rw [scale, mul_pow, Real.sq_sqrt (inv_nonneg.mpr height_pos.le)]
  have h₀ := height_pos.ne'
  have h₁ := (radiusMass_pos (d-2)).ne'
  have h₂ := (radiusMass_pos (d-1)).ne'
  field_simp

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

/-- Weak convergence of the normalized annular sums with one fixed
finite set of residue digits observed at a time. -/
def Riemann : Prop :=
  ∀ j m, Tendsto (fun r => (fullList A.lists j r).map (observe m)) atTop
    (𝓝 ((A.level (radii (d-1)) j).map (observe m)))

/-- Uniformity over the congruence levels and all markings. -/
def Major : Prop :=
  ∃ D : ℝ, ∀ ν, (ν = A.target (radii (d-1)) ∨ ∃ j, ν = A.level (radii (d-1)) j) →
    ∀ P : ProbabilityMeasure (Ambient × Bool), P.map Prod.fst = ν →
      ∀ᵐ z ∂Measure.count.prod volume, ‖pair (realKernel scale) P z‖ ≤ mixedBound D z

end FiniteBorsuk.RealSharp.System
end

/-!
# The weak limit at a fixed congruence precision

Sum the translated mesh formula over the finitely many residues allowed
at the observation level. The same calculation with test function one
gives the normalization. Use the polar integration formula and the law
of the chart with Haar noise to identify the resulting measure.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  integralBorel residueTopology residueDiscrete digitsMetric digitsOpen

theorem shell_grid {j r : ℕ} (x : InBox j r) :
    meshPoint x ∈ shell ↔
      (radius j r : ℤ)^2 ≤ 4 * normSq (raw x) ∧ normSq (raw x) ≤ (radius j r : ℤ)^2 := by
  have hp : 0 < (radius j r : ℝ) := Nat.cast_pos.mpr (radius_pos j r)
  have he : ∑ i, (meshPoint x i)^2 = (normSq (raw x) : ℝ) / (radius j r : ℝ)^2 := by
    simp only [meshPoint, div_pow, ← Finset.sum_div, normSq, raw, Int.cast_sum, Int.cast_pow]
  simp only [shell, Set.mem_ofPred_eq, he, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hp),
    div_le_iff₀ (sq_pos_of_pos hp), one_mul]
  norm_cast

variable (A : System d)

theorem mem_grid_iff {j r s : ℕ} (h : j ≤ s) (x : InBox j r) :
    x ∈ A.lattice j r ↔ meshPoint x ∈ shell ∧ record s (raw x) ∈ A.allowed j s := by
  rw [shell_grid, record, A.digits_admissible _ _ h, lattice, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, and_assoc]
  rfl

def massSum (j s r : ℕ) (g : Digits s → (Fin d → ℝ) → ℝ) :=
  ((modulus s : ℝ) / radius j r)^d *
    ∑ x ∈ A.lattice j r, g (record s (raw x)) (meshPoint x)

theorem mass_limit (j s : ℕ) (h : j ≤ s) (g : Digits s → (Fin d → ℝ) → ℝ)
    (hc : ∀ t, Continuous (g t)) :
    Tendsto (fun r => A.massSum j s r g) atTop
      (𝓝 (∑ t ∈ A.allowed j s, ∫ x in shell, g t x)) := by
  choose a ha using record_surjective s
  have ht := tendsto_finsetSum (A.allowed j s) (fun t _ =>
    mesh_limit j (modulus s) (modulus_pos s) (a t) shell shell_measurable
      (fun _ hx => shell_bound hx) shell_null (g t) (hc t))
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  have hm (x) (hx : x ∈ A.lattice j r) : record s (raw x) ∈ A.allowed j s :=
    ((A.mem_grid_iff h x).mp hx).2
  dsimp only [massSum]
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => g (record s (raw x)) (meshPoint x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  refine Finset.sum_congr ?_ ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A.mem_grid_iff h]
    change (meshPoint x ∈ shell ∧ ∀ i, (modulus s : ℤ) ∣ raw x i - a t i) ↔ _
    rw [← record_eq, ha]
    exact ⟨fun ⟨hx, he⟩ => ⟨⟨hx, he.symm ▸ ht⟩, he⟩, fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩⟩
  · intro x hx
    rw [(Finset.mem_filter.mp hx).2]
    rfl

theorem count_limit (j s : ℕ) (h : j ≤ s) :
    Tendsto (fun r => ((modulus s : ℝ) / radius j r)^d * (A.lattice j r).card) atTop
      (𝓝 ((A.allowed j s).card * volume.real shell)) := by
  have ht := A.mass_limit j s h (fun _ _ => 1) (fun _ => continuous_const)
  simpa only [massSum, setIntegral_const, smul_eq_mul, mul_one, Finset.sum_const,
    nsmul_eq_mul] using ht

theorem mesh_average (j s : ℕ) (h : j ≤ s) (f : BoundedContinuousFunction (Cube × Digits s) ℝ) :
    Tendsto (fun r =>
      ∫ y, f y ∂((fullList A.lists j r).map (observe s) : Measure (Cube × Digits s))) atTop
      (𝓝 ((∑ t ∈ A.allowed j s, (∫ x in shell, test f t x) / volume.real shell) /
        (A.allowed j s).card)) := by
  have hp : 0 < ((A.allowed j s).card : ℝ) :=
    Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have ht := (A.mass_limit j s h (test f) (continuous_test f)).div
    (A.count_limit j s h) (mul_pos hp shell_vol).ne'
  rw [← Finset.sum_div, div_div, mul_comm (volume.real shell)] -- normalize the two denominators
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Pi.div_apply]
  rw [A.empirical, massSum, mul_div_mul_left]
  have hm : 0 < (modulus s : ℝ) := Nat.cast_pos.mpr (modulus_pos _)
  have hr : 0 < (radius j r : ℝ) := Nat.cast_pos.mpr (radius_pos _ _)
  positivity

/-- Put the Haar variables together and leave the real variable last. -/
theorem swap_last {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : (X × Y) × Z => ((x.1.1,x.2),x.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have hs : MeasurePreserving Prod.swap (ν.prod ρ) (ρ.prod ν) := Measure.measurePreserving_swap
  exact ((measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ ν ρ))

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

theorem polar_average (j s : ℕ) (f : BoundedContinuousFunction (Cube × Digits s) ℝ) :
    (∫ y, f y ∂((A.level (radii (d-1)) j).map (observe s) : Measure (Cube × Digits s))) =
    (∑ t ∈ A.allowed j s, (∫ x in shell, test f t x) / volume.real shell) /
      (A.allowed j s).card := by
  let σ := (probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ)
  let B := A.law.prod uniformIntegral
  let G (x : (A.Params × IntegralSpace) × Angle × ℝ) :=
    test f (A.liftDigits j s x.1) (fun i => x.2.2 * x.2.1.val i)
  have he : G = f ∘ observe s ∘ A.liftPoint j ∘
      (fun x : (A.Params × IntegralSpace) × Angle × ℝ => ((x.1.1,x.2),x.1.2)) := rfl
  have hc : Continuous G := by
    rw [he]
    exact f.continuous.comp ((continuous_observe _).comp
      ((A.continuous_liftPoint _).comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)))
  have hi : Integrable G (B.prod σ) :=
    Integrable.of_bound hc.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hp := swap_last A.law σ uniformIntegral
  change (∫ y, f y ∂((((A.polarLaw (radii (d-1))).prod uniformIntegral).map
    (A.liftPoint j)).map (observe s))) = _
  rw [integral_map (continuous_observe s).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (f := fun y : Ambient => f (observe s y))
      (A.continuous_liftPoint j).measurable.aemeasurable
      (f.continuous.comp (continuous_observe s)).aestronglyMeasurable]
  change (∫ x, G ((x.1.1,x.2),x.1.2) ∂(A.law.prod σ).prod uniformIntegral) = _
  rw [← integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, hp.map_eq,
    integral_prod G hi]
  simp_rw [polar_shell _ (continuous_test f _)]
  exact A.lift_average j s (fun t => ∫ x : Angle × ℝ, test f t (fun i => x.2 * x.1.val i) ∂σ)

theorem grid_tendsto (j : ℕ) :
    Tendsto (fullList A.lists j) atTop (𝓝 (A.level (radii (d-1)) j)) := by
  let _ : ∀ i, BorelSpace (Cube × Digits (j+i)) := fun i => by infer_instance
  refine tendsto_of_levels (X := Ambient) (Z := fun i => Cube × Digits (j+i))
      (fun i => observe (D := Cube) (j+i)) (fun _ => continuous_observe _)
      (fun _ _ h => observe_nested _ _ (Nat.add_le_add_left h _)) ?_ ?_
  · intro x y h
    exact observe_separate x y fun i =>
      observe_nested i (j+i) (Nat.le_add_left _ _) x y (h i)
  · intro i
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [A.polar_average]
    exact A.mesh_average j (j+i) (Nat.le_add_right _ _) f

theorem riemann_proved : A.Riemann := by
  intro j m
  exact ((ProbabilityMeasure.continuous_map
    (continuous_observe (D := Cube) m)).tendsto _).comp (A.grid_tendsto j)

end FiniteBorsuk.RealSharp.System
end

/-!
# Reordering two independent samples

We may integrate first in the two copies of either component.
This will be used both to estimate oscillatory integrals and to
apply the real inversion formula before averaging the characters.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem repack :
    MeasurePreserving (fun z : (X × X) × Y × Y => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  exact (measurePreserving_prodAssoc (μ.prod ν) μ ν).comp
    (((swap_last μ μ ν).prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc (μ.prod μ) ν ν).symm MeasurableEquiv.prodAssoc))

theorem integro_swap {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    {W : Type*} [MeasurableSpace W] {τ : Measure W}
    {f : W → Z} (h : MeasurePreserving f τ ρ) {g : Z → ℂ} (hg : Measurable g) :
    (∫ w, g (f w) ∂τ) = ∫ z, g z ∂ρ := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]

theorem integrable_unit {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ]
    {g : Z → ℂ} (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ 1) : Integrable g ρ :=
  Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)

theorem split_pair (F : ((X × Y) × (X × Y)) → ℂ)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫ p, ∫ y, ∫ x, F ((p.1,x),(p.2,y)) ∂ν ∂ν ∂μ.prod μ := by
  have h := repack μ ν
  rw [← integro_swap h hf, integral_prod (fun w : (X × X) × Y × Y => F ((w.1.1,w.2.1),(w.1.2,w.2.2)))
    (integrable_unit (hf.comp h.measurable)
    (fun _ => hb _))]
  apply integral_congr_ae
  filter_upwards with p
  exact integral_prod_symm (fun z : Y × Y => F ((p.1,z.1),(p.2,z.2)))
    (integrable_unit (hf.comp ((measurable_const.prodMk measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))) (fun _ => hb _))

theorem split_bound (F : ((X × Y) × (X × Y)) → ℂ)
    (hf : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1) (B : ℝ)
    (h : ∀ p : X × X, ‖∫ y, ∫ x, F ((p.1,x),(p.2,y)) ∂ν ∂ν‖ ≤ B) :
    ‖∫ z, F z ∂(μ.prod ν).prod (μ.prod ν)‖ ≤ B := by
  rw [split_pair μ ν F hf hb]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall h)).trans ?_
  simp

end FiniteBorsuk.RealSharp.System
end
