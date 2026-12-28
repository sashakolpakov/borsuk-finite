module

public import FiniteBorsuk.HurwitzArcs
public import FiniteBorsuk.Torus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Dissection of the quaternionic torus

Fold the cell of each rational center into (0,1]⁴. Unfolding under the
integral and rescaling all four variables gives the factor N⁸.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Arc

open MeasureTheory Set
open scoped Quaternion Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def project (x : Arch) : UnitAddTorus (Fin 4) := fun i => x i

lemma project_continuous : Continuous project :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (PiLp.continuous_apply 2 _ i)

lemma project_shift (x : Arch) (k : Shift) : project (x + shift k) = project x := by
  ext i
  simp only [project, PiLp.add_apply,shift_apply, AddCircle.coe_add]
  have h : (((k i : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    simp
  rw [h,add_zero]

def period : Set Arch := {x | ∀ j, x j ∈ Ioc (0:ℝ) 1}

lemma period_measurable : MeasurableSet period := by
  rw [show period = ⋂ j, {x : Arch | x j ∈ Ioc (0:ℝ) 1} by ext; simp [period]]
  exact MeasurableSet.iInter fun j =>
    (PiLp.continuous_apply 2 _ j).measurable measurableSet_Ioc

lemma period_translate (x : Arch) : ∃ k : Shift, x + shift k ∈ period := by
  refine ⟨fun j => 1 - ⌈x j⌉,fun j => ?_⟩
  rw [PiLp.add_apply,shift_apply,mem_Ioc]
  push_cast
  have h := Int.ceil_eq_iff.mp (rfl : ⌈x j⌉ = ⌈x j⌉)
  constructor <;> linarith only [h.1,h.2]

lemma period_inj {x : Arch} {k l : Shift}
    (hk : x + shift k ∈ period) (hl : x + shift l ∈ period) : k = l := by
  funext i
  have h (m : Shift) (hm : x + shift m ∈ period) : ⌈x i⌉ + m i = 1 := by
    rw [← Int.ceil_add_intCast,Int.ceil_eq_iff]
    have h' := hm i
    rw [PiLp.add_apply,shift_apply,mem_Ioc] at h'
    simpa using h'
  have hk' := h k hk
  have hl' := h l hl
  omega

lemma period_bound : period ⊆ Metric.closedBall (0:Arch) 2 := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,← e.symm.norm_map]
  have he (i) : entries (e.symm x) i = x i := by fin_cases i <;> rfl
  simpa only [mul_one] using norm_bound (x := e.symm x) zero_le_one
    (fun i => by rw [he,abs_of_pos (hx i).1]; exact (hx i).2)

def folded (N : ℕ) (i : Frequency) (k : Shift) :=
  {x | x - shift k ∈ cell N i} ∩ period

def lifted (N : ℕ) (i : Frequency) (k : Shift) :=
  cell N i ∩ {x | x + shift k ∈ period}

def periodCell (N : ℕ) (i : Frequency) := ⋃ k, folded N i k

lemma folded_measurable (N : ℕ) (i : Frequency) (k : Shift) :
    MeasurableSet (folded N i k) :=
  ((measurable_id.sub_const (shift k)) (measurable_cell N i)).inter period_measurable

lemma lifted_measurable (N : ℕ) (i : Frequency) (k : Shift) :
    MeasurableSet (lifted N i k) :=
  (measurable_cell N i).inter ((measurable_id.add_const (shift k)) period_measurable)

lemma periodCell_measurable (N : ℕ) (i : Frequency) : MeasurableSet (periodCell N i) :=
  MeasurableSet.iUnion (folded_measurable N i)

variable {N : ℕ}

lemma folded_disjoint (hN : 5 ≤ N) (i : Frequency) : Set.univ.PairwiseDisjoint (folded N i) := by
  rw [Set.pairwiseDisjoint_iff]
  rintro k _ l _ ⟨_,hk,hl⟩
  exact (cell_unique hN hk.1 hl.1).2

lemma lifted_disjoint (N : ℕ) (i : Frequency) : Set.univ.PairwiseDisjoint (lifted N i) := by
  rw [Set.pairwiseDisjoint_iff]
  rintro k _ l _ ⟨_,hk,hl⟩
  exact period_inj hk.2 hl.2

lemma periodCell_disjoint (hN : 5 ≤ N) : Set.univ.PairwiseDisjoint (periodCell N) := by
  rw [Set.pairwiseDisjoint_iff]
  rintro i _ j _ ⟨θ,hi,hj⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hi
  obtain ⟨l,hl⟩ := mem_iUnion.mp hj
  exact (cell_unique hN hk.1 hl.1).1

lemma lifted_union (N : ℕ) (i : Frequency) : ⋃ k, lifted N i k = cell N i := by
  ext θ
  rw [mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact hk.1
  · intro h
    obtain ⟨k,hk⟩ := period_translate θ
    exact ⟨k,h,hk⟩

lemma periodCell_union (hN : 5 ≤ N) : ⋃ i, periodCell N i = period := by
  ext θ
  unfold periodCell
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨_,_,h⟩
    exact h.2
  · intro h
    obtain ⟨i,k,hk⟩ := cell_cover (by omega : 0 < N) θ
    exact ⟨i,k,hk,h⟩

lemma cell_bound (hN : 5 ≤ N) (i : Frequency) : cell N i ⊆ Metric.closedBall (center i) 2 := by
  intro θ h
  rw [Metric.mem_closedBall,dist_eq_norm]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (le_mul_of_one_le_right (norm_nonneg _) hn).trans
    ((le_mul_of_one_le_right (by positivity) (height_one i)).trans h.1.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddTorus (Fin 4) → E}

lemma integral_period (f : UnitAddTorus (Fin 4) → E) :
    (∫ x in period, f (project x)) = ∫ θ, f θ := by
  let e' := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  simp only [zero_add]
  exact hp.setIntegral_preimage_emb e'.measurableEmbedding
    (fun x : Fin 4 → ℝ => f (fun j => x j)) {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}

lemma integral_folded (f : UnitAddTorus (Fin 4) → E) (N : ℕ) (i : Frequency) (k : Shift) :
    (∫ x in folded N i k, f (project x)) = ∫ x in lifted N i k, f (project x) := by
  rw [← integral_indicator (folded_measurable N i k),
    ← integral_indicator (lifted_measurable N i k),
    ← integral_add_right_eq_self ((folded N i k).indicator (fun x => f (project x))) (shift k)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator_apply,folded,lifted,mem_inter_iff,mem_ofPred,
    add_sub_cancel_right,project_shift]

lemma integral_periodCell (hN : 5 ≤ N) (hf : Continuous f) (i : Frequency) :
    (∫ x in periodCell N i, f (project x)) = ∫ x in cell N i, f (project x) := by
  have hi (z : Arch) : IntegrableOn (fun x => f (project x)) (Metric.closedBall z 2) :=
    ((hf.comp project_continuous).continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have hpint : IntegrableOn (fun x => f (project x)) (⋃ k, folded N i k) := by
    apply (hi 0).mono_set
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact period_bound hk.2
  have hlint : IntegrableOn (fun x => f (project x)) (⋃ k, lifted N i k) := by
    rw [lifted_union]
    exact (hi _).mono_set (cell_bound hN i)
  unfold periodCell
  rw [← lifted_union N i, integral_iUnion (folded_measurable N i) (Set.pairwise_univ.mp (folded_disjoint hN i)) hpint,
    integral_iUnion (lifted_measurable N i) (Set.pairwise_univ.mp (lifted_disjoint N i)) hlint]
  exact tsum_congr (integral_folded f N i)

lemma integral_mask (N : ℕ) (i : Frequency) (f : UnitAddTorus (Fin 4) → E) :
    (∫ t, mask N (i,t) • f (project (point N i t))) =
      (N:ℝ)^8 • ∫ x in cell N i, f (project x) := by
  let g (y : Arch) := (cell N i).indicator (fun x => f (project x)) (center i + y)
  have he (t : Arch) : mask N (i,t) • f (project (point N i t)) = g (((N:ℝ)^2)⁻¹ • t) := by
    change mask N (i,t) • f (project (point N i t)) =
      (cell N i).indicator (fun x => f (project x)) (point N i t)
    by_cases h : point N i t ∈ cell N i <;> simp [mask,h]
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g (sq_nonneg _)]
  unfold g
  rw [integral_add_left_eq_self,integral_indicator (measurable_cell _ _),
    finrank_euclideanSpace,Fintype.card_fin,← pow_mul]

theorem hasSum_dissection (hN : 5 ≤ N) (hf : Continuous f) :
    HasSum (fun i : Frequency => ∫ t, mask N (i,t) • f (project (point N i t)))
      ((N : ℝ)^8 • ∫ θ, f θ) := by
  have hi : IntegrableOn (fun x => f (project x)) (⋃ i, periodCell N i) := by
    rw [periodCell_union hN]
    exact (((hf.comp project_continuous).continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set period_bound
  have h := hasSum_integral_iUnion (periodCell_measurable N) (Set.pairwise_univ.mp (periodCell_disjoint hN)) hi
  rw [periodCell_union hN, integral_period] at h
  refine (h.const_smul ((N:ℝ)^8)).congr_fun fun i => ?_
  rw [integral_mask,integral_periodCell hN hf]

/-- The exact product-measure dissection for a continuous function on the torus. -/
theorem dissection [CompleteSpace E] (hN : 5 ≤ N) (hf : Continuous f)
    (g : Frequency × Arch → E) (hg : Integrable g spectral)
    (he : ∀ i t, g (i,t) = mask N (i,t) • f (project (point N i t))) :
    (∫ z, g z ∂spectral) = (N:ℝ)^8 • ∫ θ, f θ := by
  unfold spectral at *
  rw [integral_prod g hg,integral_countable hg.integral_prod_left,
    ← (hasSum_dissection hN hf).tsum_eq]
  refine tsum_congr fun i => ?_
  simp [measureReal_def,he]

end FiniteBorsuk.Hurwitz.Arc
