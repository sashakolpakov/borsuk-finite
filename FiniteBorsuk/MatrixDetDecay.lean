module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# From a singular-value bound to characteristic function decay

The squared singular values are listed in decreasing order. If a value
in the tail reaches the cutoff, all the first r values reach it. Otherwise
the tail alone suffices, by the chord inequality for the logarithm.
-/

@[expose] public noncomputable section

open Finset

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k r ℓ : ℕ} {x : ℝ} {z : ℂ}

/-- Spectral data at a single frequency, after rescaling by √r. -/
def Spectrum (k r ℓ : ℕ) (x : ℝ) (z : ℂ) : Prop :=
  ∃ s : Fin k → ℝ, (∀ i, 0 ≤ s i) ∧ Antitone s ∧
    (∑ i, s i) = r*x ∧ 2 * (∑ i ∈ univ.filter (fun i => i.val < r), s i) ≤ r*x ∧
    ‖z‖^8 * (∏ i, (1 + 4*s i))^ℓ ≤ 1

private lemma sum_cutoff (hx : 0 ≤ x) {s : Fin k → ℝ} (hs : ∀ i, 0 ≤ s i)
    (ha : Antitone s) (ht : (∑ i, s i) = r*x)
    (hb : 2 * (∑ i ∈ univ.filter (fun i => i.val < r), s i) ≤ r*x) :
    r*x ≤ ∑ i, min (4*s i) x := by
  have hn (i : Fin k) : 0 ≤ min (4*s i) x :=
    le_min (mul_nonneg (by norm_num) (hs i)) hx
  by_cases h : ∃ j : Fin k, r ≤ j.val ∧ x ≤ 4*s j
  · obtain ⟨j,hj,h⟩ := h
    calc
      (r:ℝ)*x = ∑ _i ∈ univ.filter (fun i : Fin k => i.val < r), x := by
        rw [sum_const,Fin.card_filter_val_lt,min_eq_right (hj.trans j.isLt.le),nsmul_eq_mul]
      _ ≤ ∑ i ∈ univ.filter (fun i => i.val < r), min (4*s i) x := by
        apply sum_le_sum
        intro i hi
        have hij : i ≤ j := ((mem_filter.mp hi).2.le.trans hj)
        exact le_min (h.trans (mul_le_mul_of_nonneg_left (ha hij) (by norm_num))) le_rfl
      _ ≤ ∑ i, min (4*s i) x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hn i)
  · let T := univ.filter (fun i : Fin k => ¬ i.val < r)
    have hpart : (∑ i ∈ univ.filter (fun i => i.val < r), s i) + (∑ i ∈ T, s i) =
        r*x := (sum_filter_add_sum_filter_not _ _ _).trans ht
    have hrx : 0 ≤ (r:ℝ)*x := by positivity
    calc
      (r:ℝ)*x ≤ 4 * ∑ i ∈ T, s i := by linarith only [hpart,hb,hrx]
      _ = ∑ i ∈ T, min (4*s i) x := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => (min_eq_left ?_).symm
        exact le_of_not_ge fun hi' => h ⟨i,le_of_not_gt (mem_filter.mp hi).2,hi'⟩
      _ ≤ ∑ i, min (4*s i) x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hn i)

private lemma log_cutoff (hx : 0 < x) {u : ℝ} (hu : 0 ≤ u) :
    min u x * Real.log (1+x) ≤ x * Real.log (1+u) := by
  let a := min u x / x
  have ha : 0 ≤ a := div_nonneg (le_min hu hx.le) hx.le
  have ha' : a ≤ 1 := (div_le_one hx).mpr (min_le_right _ _)
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1+x ∈ Set.Ioi (0:ℝ) from add_pos one_pos hx)
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from one_pos)
    ha (sub_nonneg.mpr ha') (add_sub_cancel _ _)
  have he : a * (1+x) + (1-a)*1 = 1 + min u x := by
    unfold a
    field_simp
    ring
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,he] at h
  have h' : a * Real.log (1+x) ≤ Real.log (1+u) :=
    h.trans (Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (le_min hu hx.le))
      (add_le_add_right (min_le_left _ _) _))
  have hh := mul_le_mul_of_nonneg_left h' hx.le
  rw [← mul_assoc,show x * a = min u x from mul_div_cancel₀ _ hx.ne'] at hh
  exact hh

/-- Determinant bound valid also at zero and without a separate r ≤ k hypothesis. -/
theorem product_lower (hx : 0 ≤ x) {s : Fin k → ℝ} (hs : ∀ i, 0 ≤ s i)
    (ha : Antitone s) (ht : (∑ i, s i) = r*x)
    (hb : 2 * (∑ i ∈ univ.filter (fun i => i.val < r), s i) ≤ r*x) :
    (1+x)^r ≤ ∏ i, (1 + 4*s i) := by
  have hp (i : Fin k) : 0 < 1 + 4*s i :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (hs i))
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx,add_zero,one_pow]
    exact one_le_prod₀ fun i _ => le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (hs i))
  apply (Real.log_le_log_iff (by positivity) (prod_pos fun i _ => hp i)).mp
  rw [Real.log_pow,Real.log_prod (fun i _ => (hp i).ne')]
  apply le_of_mul_le_mul_left _ hx
  calc
    x * (r * Real.log (1+x)) = r*x * Real.log (1+x) := by ring
    _ ≤ (∑ i, min (4*s i) x) * Real.log (1+x) :=
      mul_le_mul_of_nonneg_right (sum_cutoff hx.le hs ha ht hb)
        (Real.log_nonneg (le_add_of_nonneg_right hx.le))
    _ ≤ x * ∑ i, Real.log (1+4*s i) := by
      rw [sum_mul,mul_sum]
      exact sum_le_sum fun i _ => log_cutoff hx (mul_nonneg (by norm_num) (hs i))

theorem Spectrum.decay (h : Spectrum k r ℓ x z) (hx : 0 ≤ x) :
    ‖z‖^8 * (1+x)^(r*ℓ) ≤ 1 := by
  obtain ⟨s,hs,ha,ht,hb,hz⟩ := h
  rw [pow_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (product_lower hx hs ha ht hb) ℓ) (by positivity)).trans hz

end FiniteBorsuk.MatrixModel.Gauss
