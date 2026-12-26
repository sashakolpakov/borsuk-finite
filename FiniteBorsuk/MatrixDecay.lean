module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# From squared singular values to a determinant estimate

The input f lists the squares of the singular values. The index set s
contains the largest r entries. The proof uses the fractional exponents
min(4 fᵢ/a, 1), whose sum is at least r, and Bernoulli's inequality.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixModel

variable {ι : Type*} [Fintype ι]

/-- The scalar inequality for the determinant of I + 4TTᵀ in the
Gaussian estimate. The parameter a equals the squared Frobenius norm
divided by r when s is nonempty. -/
theorem determinant_lower {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (s : Finset ι)
    (horder : ∀ i ∈ s, ∀ j ∉ s, f j ≤ f i)
    (hbudget : 2 * (∑ i ∈ s, f i) ≤ ∑ i, f i)
    {a : ℝ} (ha : 0 < a) (hscale : a * s.card = ∑ i, f i) :
    (1 + a) ^ s.card ≤ ∏ i, (1 + 4 * f i) := by
  classical
  let p (i : ι) := min (4 * f i / a) 1
  have hp (i : ι) : 0 ≤ p i :=
    le_min (div_nonneg (mul_nonneg (by norm_num) (hf i)) ha.le) zero_le_one
  have hsum : (s.card : ℝ) ≤ ∑ i, p i := by
    by_cases htop : ∀ i ∈ s, a ≤ 4 * f i
    · have h1 (i : ι) (hi : i ∈ s) : p i = 1 := min_eq_right ((one_le_div ha).mpr (htop i hi))
      calc
        _ = ∑ _i ∈ s, (1 : ℝ) := by simp
        _ = ∑ i ∈ s, p i := Finset.sum_congr rfl (fun i hi => (h1 i hi).symm)
        _ ≤ ∑ i, p i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun i _ _ => hp i)
    push Not at htop
    obtain ⟨i, hi, hsmall⟩ := htop
    have htail (j : ι) (hj : j ∈ sᶜ) : p j = 4 * f j / a := by
      refine min_eq_left ((div_le_one ha).mpr ?_)
      linarith [horder i hi j (Finset.mem_compl.mp hj)]
    calc
      _ ≤ 4 * (∑ i ∈ sᶜ, f i) / a := by
        rw [le_div_iff₀ ha, mul_comm _ a, hscale]
        linarith [s.sum_add_sum_compl f, Finset.sum_nonneg (s := sᶜ) (fun i _ => hf i)]
      _ = ∑ j ∈ sᶜ, p j := by
        rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [htail j hj, div_eq_mul_inv]
      _ ≤ ∑ j, p j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sᶜ)
        (fun j _ _ => hp j)
  calc
    _ = (1 + a) ^ (s.card : ℝ) := (Real.rpow_natCast ..).symm
    _ ≤ (1 + a) ^ (∑ i, p i) := Real.rpow_le_rpow_of_exponent_le (by linarith) hsum
    _ = ∏ i, (1 + a) ^ p i := Real.rpow_sum_of_pos (by positivity) p _
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) ?_
      intro i _
      have hb := rpow_one_add_le_one_add_mul_self (s := a) (by linarith)
        (hp i) (min_le_right _ _)
      exact hb.trans (add_le_add_right ((le_div_iff₀ ha).mp (min_le_left _ _)) _)

end FiniteBorsuk.MatrixModel
