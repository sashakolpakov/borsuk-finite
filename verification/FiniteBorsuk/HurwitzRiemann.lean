module

public import FiniteBorsuk.HurwitzGrid
public import FiniteBorsuk.HurwitzMesh

/-!
# Equidistribution on the twenty-dimensional shell

An observation retains all real coordinates and the residues at one fixed
precision. The limit of the empirical average for every observation is
normalized volume times the uniform distribution on the permitted residues.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory WithLp
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (radius interval radius_pos radius_tendsto
  modulus_pos residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric

abbrev observationMeas (j : ℕ) : MeasurableSpace (Cube × Digits j) :=
  borel (Cube × Digits j)
attribute [local instance] observationMeas
instance observationBorel (j : ℕ) : BorelSpace (Cube × Digits j) := ⟨rfl⟩

abbrev E := EuclideanSpace ℝ Axis

def shell : Set (Axis → ℝ) :=
  {x | 1 ≤ 4 * ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 ≤ 1}

lemma shell_bound {x : Axis → ℝ} (hx : x ∈ shell) (i : Axis) : |x i| ≤ 1 := by
  have h : (x i)^2 ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    hx.2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma shell_iff (x : Axis → ℝ) :
    x ∈ shell ↔ ‖toLp 2 x‖ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have he : ‖toLp 2 x‖ ^ 2 = ∑ i, (x i)^2 := by
    simpa only [ofLp_toLp, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (toLp 2 x)
  have hn := norm_nonneg (toLp 2 x)
  simp only [shell, Set.mem_ofPred_eq, Set.mem_Icc, ← he]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith

lemma shell_preimage :
    shell = (fun x : Axis → ℝ => ‖toLp 2 x‖) ⁻¹' Set.Icc (1 / 2 : ℝ) 1 :=
  Set.ext shell_iff

lemma shell_closed : IsClosed shell := by
  rw [shell_preimage]
  exact isClosed_Icc.preimage (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).norm

lemma shell_measurable : MeasurableSet shell := shell_closed.measurableSet

lemma shell_compact : IsCompact shell := by
  refine (isCompact_closedBall (0 : Axis → ℝ) 1).of_isClosed_subset shell_closed ?_
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => by rw [Real.norm_eq_abs]; exact shell_bound hx i

lemma shell_null : volume (frontier shell) = 0 := by
  have hn (r : ℝ) : volume {x : Axis → ℝ | ‖toLp 2 x‖ = r} = 0 := by
    rw [show {x : Axis → ℝ | ‖toLp 2 x‖ = r} =
      (toLp 2) ⁻¹' Metric.sphere (0 : E) r from
        Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
    rw [(PiLp.volume_preserving_toLp Axis).measure_preimage
      (Metric.isClosed_sphere.measurableSet.nullMeasurableSet), Measure.addHaar_sphere]
  rw [shell_preimage]
  apply measure_mono_null
    ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).norm.frontier_preimage_subset _)
  rw [frontier_Icc (by norm_num)]
  exact measure_union_null (hn _) (hn _)

lemma shell_vol : 0 < volume.real shell := by
  let U := {x : Axis → ℝ | 1 < 4 * ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 < 1}
  have hc : Continuous (fun x : Axis → ℝ => ∑ i, (x i)^2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have ho : IsOpen U := (isOpen_lt continuous_const (continuous_const.mul hc)).inter
    (isOpen_lt hc continuous_const)
  have hn : U.Nonempty := by
    refine ⟨fun _ => (1:ℝ)/6,?_⟩
    norm_num [U,Axis]
  have hv : 0 < volume shell := (ho.measure_pos volume hn).trans_le
    (measure_mono fun _ h => ⟨h.1.le,h.2.le⟩)
  exact ENNReal.toReal_pos hv.ne' shell_compact.measure_ne_top

lemma shell_grid {j r : ℕ} (x : InBox j r) :
    meshPoint x ∈ shell ↔
      (radius j r : ℤ)^2 ≤ 4 * normSq (raw x) ∧ normSq (raw x) ≤ (radius j r : ℤ)^2 := by
  have hp : 0 < (radius j r : ℝ) := Nat.cast_pos.mpr (radius_pos j r)
  have he : ∑ i, (meshPoint x i)^2 = (normSq (raw x) : ℝ) / (radius j r : ℝ)^2 := by
    simp only [meshPoint, div_pow, ← Finset.sum_div, normSq, raw, Int.cast_sum, Int.cast_pow]
  simp only [shell, Set.mem_ofPred_eq, he, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hp),
    div_le_iff₀ (sq_pos_of_pos hp), one_mul]
  norm_cast

namespace Cylinders

variable (A : Cylinders)

def allowed (j s : ℕ) : Finset (Digits s) :=
  Finset.univ.filter fun t => ∃ a, record s a = t ∧ record j a ∈ A.residues j

lemma allowed_nonempty (j s : ℕ) : (A.allowed j s).Nonempty := by
  obtain ⟨t,ht⟩ := A.nonempty j
  obtain ⟨x,rfl⟩ := record_surjective j t
  exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl,ht⟩⟩

@[simp] lemma allowed_self (j : ℕ) : A.allowed j j = A.residues j := by
  ext t
  obtain ⟨v,rfl⟩ := record_surjective j t
  simp only [allowed,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨_,he,hm⟩ => he ▸ hm,fun h => ⟨v,rfl,h⟩⟩

lemma mem_grid_iff {j r s : ℕ} (h : j ≤ s) (x : InBox j r) :
    x ∈ A.lattice j r ↔ meshPoint x ∈ shell ∧ record s (raw x) ∈ A.allowed j s := by
  rw [shell_grid,lattice,Finset.mem_filter,allowed,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact fun h => ⟨raw x,rfl,h⟩
  · rintro ⟨a,ha,ha'⟩
    have he : record j a = record j (raw x) := digits_nested h ha
    exact he ▸ ha'

def massSum (j s r : ℕ) (g : Digits s → (Axis → ℝ) → ℝ) :=
  ((System.modulus s : ℝ) / radius j r)^20 *
    ∑ x ∈ A.lattice j r, g (record s (raw x)) (meshPoint x)

theorem mass_limit (j s : ℕ) (h : j ≤ s) (g : Digits s → (Axis → ℝ) → ℝ)
    (hc : ∀ t, Continuous (g t)) :
    Tendsto (fun r => A.massSum j s r g) atTop
      (𝓝 (∑ t ∈ A.allowed j s, ∫ x in shell, g t x)) := by
  choose a ha using record_surjective s
  let seq : Mesh.Sequence := ⟨radius j,radius_pos j,radius_tendsto j⟩
  have ht := tendsto_finsetSum (A.allowed j s) (fun t _ =>
    Mesh.mesh_limit seq (System.modulus s) (modulus_pos s) (a t) shell shell_measurable
      (fun _ hx => shell_bound hx) shell_null (g t) (hc t))
  rw [show Fintype.card Axis = 20 by decide] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  have hm (x) (hx : x ∈ A.lattice j r) : record s (raw x) ∈ A.allowed j s :=
    ((A.mem_grid_iff h x).mp hx).2
  dsimp only [massSum]
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun x => g (record s (raw x)) (meshPoint x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  refine Finset.sum_congr ?_ ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change InBox j r at x
    change (meshPoint x ∈ shell ∧ ∀ i, (System.modulus s : ℤ) ∣ raw x i - a t i) ↔
      x ∈ ((A.lattice j r).filter fun y => record s (raw y) = t)
    rw [Finset.mem_filter, A.mem_grid_iff h]
    rw [← record_eq, ha]
    exact ⟨fun ⟨hx,he⟩ => ⟨⟨hx,he.symm ▸ ht⟩,he⟩, fun ⟨⟨hx,_⟩,he⟩ => ⟨hx,he⟩⟩
  · intro x hx
    change InBox j r at x
    change x ∈ ((A.lattice j r).filter fun y => record s (raw y) = t) at hx
    change g t (meshPoint x) = g (record s (raw x)) (meshPoint x)
    rw [(Finset.mem_filter.mp hx).2]

theorem count_limit (j s : ℕ) (h : j ≤ s) :
    Tendsto (fun r => ((System.modulus s : ℝ) / radius j r)^20 * (A.lattice j r).card) atTop
      (𝓝 ((A.allowed j s).card * volume.real shell)) := by
  have ht := A.mass_limit j s h (fun _ _ => 1) (fun _ => continuous_const)
  simpa only [massSum,setIntegral_const,smul_eq_mul,mul_one,Finset.sum_const,nsmul_eq_mul] using ht

def test {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ)
    (t : Digits s) (x : Axis → ℝ) := f (toCube x,t)

lemma continuous_test {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ) (t : Digits s) :
    Continuous (test f t) := f.continuous.comp (continuous_toCube.prodMk continuous_const)

theorem empirical {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ) (j r : ℕ) :
    (∫ y, f y ∂((fullList A.lists j r).map (observe s) : Measure (Cube × Digits s))) =
    (∑ x ∈ A.lattice j r, test f (record s (raw x)) (meshPoint x)) / (A.lattice j r).card := by
  rw [fullList, projection]
  change (∫ y, f y ∂(((uniformOn Set.univ).map (A.lists.point j r)).map (observe s))) = _
  rw [integral_map (continuous_observe s).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map (f := fun y : Ambient => f (observe s y))
      (measurable_of_finite (A.lists.point j r)).aemeasurable
      (f.continuous.comp (continuous_observe s)).aestronglyMeasurable,System.uniform_sum]
  congr 1
  · refine (Fintype.sum_equiv (A.indexEquiv j r) _
      (fun x => test f (record s (raw x.val)) (meshPoint x.val)) (fun _ => rfl)).trans ?_
    exact Finset.sum_coe_sort (A.lattice j r) (fun x => test f (record s (raw x)) (meshPoint x))
  · exact congrArg Nat.cast (Nat.sub_add_cancel (A.lattice_pos j r))

def average {s : ℕ} (S : Finset (Digits s)) (f : BoundedContinuousFunction (Cube × Digits s) ℝ) :=
  (∑ t ∈ S, (∫ x in shell, test f t x) / volume.real shell) / S.card

theorem mesh_average (j s : ℕ) (h : j ≤ s) (f : BoundedContinuousFunction (Cube × Digits s) ℝ) :
    Tendsto (fun r =>
      ∫ y, f y ∂((fullList A.lists j r).map (observe s) : Measure (Cube × Digits s))) atTop
      (𝓝 (average (A.allowed j s) f)) := by
  have hp : 0 < ((A.allowed j s).card : ℝ) :=
    Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have ht := (A.mass_limit j s h (test f) (continuous_test f)).div
    (A.count_limit j s h) (mul_pos hp shell_vol).ne'
  rw [average,← Finset.sum_div,div_div,mul_comm (volume.real shell)]
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [Pi.div_apply]
  rw [A.empirical,massSum,mul_div_mul_left]
  have hm : 0 < (System.modulus s : ℝ) := Nat.cast_pos.mpr (modulus_pos _)
  have hr : 0 < (radius j r : ℝ) := Nat.cast_pos.mpr (radius_pos _ _)
  positivity

/-- A subsequence gives existence of a law. All finite observations of it
are explicit, so the full sequence has this same limit. -/
theorem exists_level (j : ℕ) : ∃ P : ProbabilityMeasure Ambient,
    ∀ s, j ≤ s → ∀ f : BoundedContinuousFunction (Cube × Digits s) ℝ,
      (∫ y, f y ∂(P.map (observe s) : Measure (Cube × Digits s))) =
        average (A.allowed j s) f := by
  obtain ⟨P,φ,hφ,hP⟩ := CompactSpace.tendsto_subseq (fullList A.lists j)
  refine ⟨P,fun s hs f => ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP
    (continuous_observe s)
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f)
    ((A.mesh_average j s hs f).comp hφ.tendsto_atTop)

def level (j : ℕ) : ProbabilityMeasure Ambient := (A.exists_level j).choose

theorem level_average {j s : ℕ} (h : j ≤ s) (f : BoundedContinuousFunction (Cube × Digits s) ℝ) :
    (∫ y, f y ∂((A.level j).map (observe s) : Measure (Cube × Digits s))) =
      average (A.allowed j s) f :=
  (A.exists_level j).choose_spec s h f

theorem grid_tendsto (j : ℕ) :
    Tendsto (fullList A.lists j) atTop (𝓝 (A.level j)) := by
  let _ : ∀ i, BorelSpace (Cube × Digits (j+i)) := fun i => by infer_instance
  refine tendsto_of_levels (X := Ambient) (Z := fun i => Cube × Digits (j+i))
    (fun i => observe (j+i)) (fun _ => continuous_observe _)
    (fun _ _ h => observe_nested _ _ (Nat.add_le_add_left h _)) ?_ ?_
  · intro x y h
    exact observe_separate x y fun i =>
      observe_nested i (j+i) (Nat.le_add_left _ _) x y (h i)
  · intro i
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    rw [A.level_average (Nat.le_add_right j i)]
    exact A.mesh_average j (j+i) (Nat.le_add_right j i) f

/-- The limiting law has the prescribed distribution at each finite stage. -/
def Matches (μ : ProbabilityMeasure Ambient) : Prop :=
  ∀ j, ∀ f : BoundedContinuousFunction (Cube × Digits j) ℝ,
    (∫ y, f y ∂(μ.map (observe j) : Measure (Cube × Digits j))) = average (A.residues j) f

theorem congruence_limit {μ : ProbabilityMeasure Ambient} (hm : A.Matches μ) :
    Tendsto A.level atTop (𝓝 μ) := by
  let _ : ∀ j, BorelSpace (Cube × Digits j) := fun j => by infer_instance
  refine tendsto_of_matching_levels (X := Ambient) (Z := fun j => Cube × Digits j)
    observe continuous_observe observe_nested observe_separate tendsto_id ?_
  refine Eventually.of_forall fun j => ?_
  change (A.level j).map (observe j) = μ.map (observe j)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [A.level_average le_rfl, A.allowed_self, hm j]

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
