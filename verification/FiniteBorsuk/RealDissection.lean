module

public import FiniteBorsuk.RealArcs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration on the scalar dissection

Fold the real cells into one period, grouped by the rational center
modulo the integers. For each center we undo all integer shifts and
substitute t = N²(θ - r). Both the regrouping and the final series
are justified by countable additivity for integrable functions.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer.Arc

open MeasureTheory Set
open scoped Classical

abbrev Center := {r : ℚ // r ∈ Set.Ico 0 1}

/-- A cell of the complete real partition, cut down to a single period. -/
def folded (N : ℕ) (r : Center) (k : ℤ) : Set ℝ :=
  cell N (r.val + k) ∩ Ico 0 1

/-- The portion of the cell at r that folds into the period by translation by k. -/
def lifted (N : ℕ) (r : Center) (k : ℤ) : Set ℝ :=
  cell N r.val ∩ ((fun x : ℝ => x + k) ⁻¹' Ico 0 1)

def periodCell (N : ℕ) (r : Center) : Set ℝ := ⋃ k : ℤ, folded N r k

theorem folded_measurable (N : ℕ) (r : Center) (k : ℤ) : MeasurableSet (folded N r k) :=
  (cell_measurable _ _).inter measurableSet_Ico

theorem lifted_measurable (N : ℕ) (r : Center) (k : ℤ) : MeasurableSet (lifted N r k) :=
  (cell_measurable _ _).inter ((measurable_id.add_const (k : ℝ)) measurableSet_Ico)

theorem periodCell_measurable (N : ℕ) (r : Center) : MeasurableSet (periodCell N r) :=
  MeasurableSet.iUnion (folded_measurable N r)

theorem folded_disjoint (N : ℕ) (r : Center) : Pairwise (Function.onFun Disjoint (folded N r)) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact h (Int.cast_injective (add_left_cancel (cell_unique hx.1 hx'.1)))

theorem lifted_disjoint (N : ℕ) (r : Center) : Pairwise (Function.onFun Disjoint (lifted N r)) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hk : ⌊x + (k : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr hx.2
  have hl : ⌊x + (l : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr hx'.2
  rw [Int.floor_add_intCast] at hk hl
  exact h (add_left_cancel (hk.trans hl.symm))

theorem periodCell_disjoint (N : ℕ) : Pairwise (Function.onFun Disjoint (periodCell N)) := by
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx'
  have he := congrArg Int.fract (cell_unique hk.1 hl.1)
  rw [Int.fract_add_intCast, Int.fract_add_intCast, Int.fract_eq_self.mpr r.prop,
    Int.fract_eq_self.mpr s.prop] at he
  exact hrs (Subtype.ext he)

theorem lifted_union (N : ℕ) (r : Center) : ⋃ k : ℤ, lifted N r k = cell N r.val := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact hk.1
  · intro hx
    refine ⟨-⌊x⌋, hx, ?_⟩
    change x + ((-⌊x⌋ : ℤ) : ℝ) ∈ Ico 0 1
    rw [← Int.floor_eq_zero_iff, Int.floor_add_intCast, add_neg_cancel]

theorem periodCell_union {N : ℕ} (hN : 0 < N) : ⋃ r : Center, periodCell N r = Ico 0 1 := by
  ext x
  unfold periodCell
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨r, k, hk⟩
    exact hk.2
  · intro hx
    obtain ⟨q, hq⟩ := cell_cover hN x
    refine ⟨⟨Int.fract q, Int.fract_nonneg q, Int.fract_lt_one q⟩, ⌊q⌋, ?_, hx⟩
    change x ∈ cell N (Int.fract q + ⌊q⌋)
    rwa [Int.fract_add_floor]

theorem cell_bounded {N : ℕ} (hN : 0 < N) (r : ℚ) :
    cell N r ⊆ Icc ((r : ℝ) - 1) ((r : ℝ) + 1) := by
  intro x hx
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have h : |x - r| ≤ 1 := calc
    _ ≤ |x - r| * N := le_mul_of_one_le_right (abs_nonneg _) hn
    _ ≤ |x - r| * N * r.den :=
      le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hd
    _ ≤ 1 := (cell_subset N r hx).2
  rw [abs_le] at h
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {f : ℝ → E}

/-- Shifting one piece by an integer preserves the integral. -/
theorem integral_folded (hp : Function.Periodic f 1) (N : ℕ) (r : Center) (k : ℤ) :
    ∫ x in folded N r k, f x = ∫ x in lifted N r k, f x := by
  have hperiod : Function.Periodic f (k : ℝ) := by simpa using hp.int_mul k
  rw [← integral_indicator (folded_measurable N r k),
    ← integral_indicator (lifted_measurable N r k),
    ← integral_add_right_eq_self ((folded N r k).indicator f) (k : ℝ)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator_apply, folded, lifted, mem_inter_iff, mem_preimage,
    cell_periodic, hperiod x]

theorem integral_periodCell (hN : 0 < N) (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntegrableOn f (Icc a b)) (r : Center) :
    ∫ x in periodCell N r, f x = ∫ x in cell N r.val, f x := by
  have hpint : IntegrableOn f (⋃ k, folded N r k) := by
    apply (hi 0 1).mono_set
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact Ico_subset_Icc_self hk.2
  have hlint : IntegrableOn f (⋃ k, lifted N r k) := by
    rw [lifted_union]
    exact (hi _ _).mono_set (cell_bounded hN _)
  unfold periodCell
  rw [← lifted_union N r, integral_iUnion (folded_measurable N r) (folded_disjoint N r) hpint,
    integral_iUnion (lifted_measurable N r) (lifted_disjoint N r) hlint]
  exact tsum_congr (integral_folded hp N r)

/-- The absolute Jacobian is N² and no extra factor of the denominator
is present. The mask includes the tie-breaking rule. -/
theorem integral_mask (N : ℕ) (r : ℚ) (f : ℝ → E) :
    (∫ t : ℝ, mask N r t • f (point N r t)) =
      (N : ℝ)^2 • ∫ x in cell N r, f x := by
  let g (y : ℝ) := (cell N r).indicator f ((r : ℝ) + y)
  have he (t : ℝ) : mask N r t • f (point N r t) = g (t / (N : ℝ)^2) := by
    change mask N r t • f (point N r t) = (cell N r).indicator f (point N r t)
    by_cases h : point N r t ∈ cell N r <;> simp [mask, h]
  simp_rw [he]
  rw [Measure.integral_comp_div g, abs_of_nonneg (sq_nonneg _)]
  unfold g
  rw [integral_add_left_eq_self, integral_indicator (cell_measurable _ _)]

/-- The scaled integrals form a convergent sum in any real normed vector space. -/
theorem hasSum_dissection (hN : 0 < N) (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntegrableOn f (Icc a b)) :
    HasSum (fun r : Center => ∫ t : ℝ, mask N r.val t • f (point N r.val t))
      ((N : ℝ)^2 • ∫ θ in Ico 0 1, f θ) := by
  have hi' : IntegrableOn f (⋃ r, periodCell N r) := by
    rw [periodCell_union hN]
    exact (hi 0 1).mono_set Ico_subset_Icc_self
  have h := hasSum_integral_iUnion (periodCell_measurable N) (periodCell_disjoint N) hi'
  rw [periodCell_union hN] at h
  refine (h.const_smul ((N : ℝ)^2)).congr_fun fun r => ?_
  rw [integral_mask, integral_periodCell hN hp hi]

theorem dissection_smul (hN : 0 < N) (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntegrableOn f (Icc a b)) :
    (∑' r : Center, ∫ t : ℝ, mask N r.val t • f (point N r.val t)) =
      (N : ℝ)^2 • ∫ θ in Ico 0 1, f θ :=
  (hasSum_dissection hN hp hi).tsum_eq

theorem dissection (hN : 0 < N) {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntegrableOn f (Icc a b)) :
    (∑' r : Center, ∫ t : ℝ, mask N r.val t * f (point N r.val t)) =
      (N : ℝ)^2 * ∫ θ in Ico 0 1, f θ := by
  simpa only [smul_eq_mul] using dissection_smul hN hp hi

/-- Dissection for the actual spectral product law, indexed by any
countable copy of the rational centers modulo one. -/
theorem dissection_prod {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (e : α ≃ Center) {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hi : ∀ a b, IntegrableOn f (Icc a b)) (k : α × ℝ → ℝ)
    (hk : Integrable k (Measure.count.prod volume))
    (he : ∀ a t, k (a,t) = mask N (e a).val t * f (point N (e a).val t)) :
    (∫ z, k z ∂Measure.count.prod volume) = (N : ℝ)^2 * ∫ θ in Ico 0 1, f θ := by
  rw [integral_prod k hk, integral_countable hk.integral_prod_left, ← dissection hN hp hi]
  refine Eq.trans ?_ (e.tsum_eq (fun r => ∫ t, mask N r.val t * f (point N r.val t)))
  apply tsum_congr
  intro a
  simp [measureReal_def, he]

end FiniteBorsuk.RealTransfer.Arc
