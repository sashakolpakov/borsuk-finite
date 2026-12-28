import FiniteBorsuk.RealNine
import FiniteBorsuk.RealCounting
import FiniteBorsuk.RealMesh
import FiniteBorsuk.RealPolar
import FiniteBorsuk.RealFiber

/-!
# The weak limit at a fixed congruence precision

Sum the translated mesh formula over the finitely many residues allowed
at the observation level. The same calculation with test function one
gives the normalization. Use the polar integration formula and the law
of the chart with Haar noise to identify the resulting measure.
-/

noncomputable section
open MeasureTheory Filter Topology ShadowVerification.Spherical
open FiniteBorsuk.RealCap FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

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

variable (A : System 9)

theorem mem_grid_iff {j r s : ℕ} (h : j ≤ s) (x : InBox j r) :
    x ∈ A.lattice j r ↔ meshPoint x ∈ shell ∧ record s (raw x) ∈ A.allowed j s := by
  rw [shell_grid, record, A.digits_admissible _ _ h, lattice, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, and_assoc]
  rfl

def massSum (j s r : ℕ) (g : Digits s → (Fin 9 → ℝ) → ℝ) :=
  ((modulus s : ℝ) / radius j r)^9 *
    ∑ x ∈ A.lattice j r, g (record s (raw x)) (meshPoint x)

theorem mass_limit (j s : ℕ) (h : j ≤ s) (g : Digits s → (Fin 9 → ℝ) → ℝ)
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
    Tendsto (fun r => ((modulus s : ℝ) / radius j r)^9 * (A.lattice j r).card) atTop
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
    (∫ y, f y ∂((A.level (radii 8) j).map (observe s) : Measure (Cube × Digits s))) =
    (∑ t ∈ A.allowed j s, (∫ x in shell, test f t x) / volume.real shell) /
      (A.allowed j s).card := by
  let σ := (probability (volume : Measure E)).prod (radii 8 : Measure ℝ)
  let B := A.law.prod uniformIntegral
  let G (x : (A.Params × IntegralSpace) × S × ℝ) :=
    test f (A.liftDigits j s x.1) (fun i => x.2.2 * x.2.1.val i)
  have he : G = f ∘ observe s ∘ A.liftPoint j ∘
      (fun x : (A.Params × IntegralSpace) × S × ℝ => ((x.1.1,x.2),x.1.2)) := rfl
  have hc : Continuous G := by
    rw [he]
    exact f.continuous.comp ((continuous_observe _).comp
      ((A.continuous_liftPoint _).comp
        ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)))
  have hi : Integrable G (B.prod σ) :=
    Integrable.of_bound hc.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hp := swap_last A.law σ uniformIntegral
  change (∫ y, f y ∂((((A.polarLaw (radii 8)).prod uniformIntegral).map
    (A.liftPoint j)).map (observe s))) = _
  rw [integral_map (continuous_observe s).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (f := fun y : Ambient => f (observe s y))
      (A.continuous_liftPoint j).measurable.aemeasurable
      (f.continuous.comp (continuous_observe s)).aestronglyMeasurable]
  change (∫ x, G ((x.1.1,x.2),x.1.2) ∂(A.law.prod σ).prod uniformIntegral) = _
  rw [← integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, hp.map_eq,
    integral_prod G hi]
  simp_rw [polar_shell _ (continuous_test f _)]
  exact A.lift_average j s (fun t => ∫ x : S × ℝ, test f t (fun i => x.2 * x.1.val i) ∂σ)

theorem grid_tendsto (j : ℕ) :
    Tendsto (fullList A.lists j) atTop (𝓝 (A.level (radii 8) j)) := by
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

end FiniteBorsuk.RealTransfer.System
