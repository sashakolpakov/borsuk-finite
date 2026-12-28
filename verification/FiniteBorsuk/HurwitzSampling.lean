module

public import FiniteBorsuk.Sampling

/-!
# Sampling a multivariate trigonometric polynomial on a grid of bounded occupancy

The samples in a given cell need not split as a product. At each step we
integrate the first variable on its cell and apply the inductive estimate
pointwise in the integrating variable. The resulting envelope does not
depend on the cell, so summing the cell integrals gives a single Parseval bound.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open Sampling MeasureTheory Real

variable {ι : Type*} {N : ℕ} {s : Finset ℤ}

private def energy (N : ℕ) (P Q : ℝ → ℂ) (t : ℝ) :=
  2 * N * ‖P t‖^2 + (N : ℝ)⁻¹ * ‖Q t‖^2

private lemma continuous_energy {P Q : ℝ → ℂ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (energy N P Q) :=
  (continuous_const.mul (hP.norm.pow 2)).add (continuous_const.mul (hQ.norm.pow 2))

private lemma sample_step (T : Finset ι) (p : ι → ℝ) (tag : ι → ℕ) (hN : 0 < N)
    (hlt : ∀ i ∈ T, tag i < N)
    (hloc : ∀ i ∈ T, p i ∈ Set.Icc ((tag i : ℝ)/N) (((tag i : ℝ)+1)/N))
    (P Q : ι → ℝ → ℂ) (hP : ∀ i, Continuous (P i)) (hQ : ∀ i, Continuous (Q i))
    (hder : ∀ i t, HasDerivAt (P i) (Q i t) t)
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ j : ℕ, ∀ t, (∑ i ∈ T with tag i = j, energy N (P i) (Q i) t) ≤ g t) :
    (∑ i ∈ T, ‖P i (p i)‖^2) ≤ ∫ t in (0:ℝ)..1, g t := by
  let a (j : ℕ) : ℝ := (j:ℝ)/N
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have width (j : ℕ) : (N:ℝ) * (a (j+1) - a j) = 1 := by
    unfold a
    push_cast
    field_simp
    ring
  have hl (i) (hi : i ∈ T) : p i ∈ Set.Icc (a (tag i)) (a (tag i + 1)) := by
    simpa only [a,Nat.cast_add,Nat.cast_one] using hloc i hi
  have hoff : ∀ i ∈ T, tag i ∈ Finset.range N := fun i hi => Finset.mem_range.mpr (hlt i hi)
  rw [← Finset.sum_fiberwise_of_maps_to hoff]
  apply le_trans (b := ∑ j ∈ Finset.range N, ∫ t in a j..a (j+1), g t)
  · refine Finset.sum_le_sum fun j _ => ?_
    let S := T.filter fun i => tag i = j
    have hc (i) : Continuous (energy N (P i) (Q i)) := continuous_energy (hP i) (hQ i)
    apply le_trans (b := ∑ i ∈ S, ∫ t in a j..a (j+1), energy N (P i) (Q i) t)
    · refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨him,rfl⟩ := Finset.mem_filter.mp hi
      exact interval_l2 (hQ i) (hder i) hpos (width _) (hl i him)
    rw [← intervalIntegral.integral_finsetSum
      (f := fun i => energy N (P i) (Q i)) (fun i _ => (hc i).intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hpos.le
    · exact (continuous_finsetSum S fun i _ => hc i).intervalIntegrable _ _
    · exact hg.intervalIntegrable _ _
    · exact h j
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (f := g) (fun j _ => hg.intervalIntegrable _ _),
    show a 0 = 0 by simp [a], show a N = 1 by exact div_self hpos.ne']

private def extend (u : s → ℂ) (i : ℤ) := if hi : i ∈ s then u ⟨i,hi⟩ else 0

private lemma line_integral (hN : 0 < N) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N) (u : s → ℂ) :
    (∫ t in (0:ℝ)..1, energy N (poly s (extend u)) (poly s (derivCoeff (extend u))) t) ≤
      ((N:ℝ) * (2 + (2*π)^2)) * ∑ i, ‖u i‖^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  unfold energy
  rw [intervalIntegral.integral_add
    (f := fun t => 2 * (N:ℝ) * ‖poly s (extend u) t‖^2)
    (g := fun t => (N:ℝ)⁻¹ * ‖poly s (derivCoeff (extend u)) t‖^2)
    ((continuous_const.mul ((poly_continuous _ _).norm.pow 2)).intervalIntegrable _ _)
    ((continuous_const.mul ((poly_continuous _ _).norm.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,parseval]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (deriv_l2 s (extend u) hs)
    (inv_nonneg.mpr hn.le)) _)
  have he : (∑ i ∈ s, ‖extend u i‖^2) = ∑ i, ‖u i‖^2 := by
    rw [← Finset.sum_coe_sort]
    simp [extend]
  rw [he]
  apply le_of_eq
  field_simp

/-- The multivariate trigonometric polynomial with integer box frequencies. -/
def evalBox {d : ℕ} (u : (Fin d → s) → ℂ) (z : Fin d → ℝ) : ℂ :=
  ∑ y, u y * ∏ j, wave (y j) (z j)

private lemma evalBox_continuous {d : ℕ} (P : (Fin d → s) → ℝ → ℂ)
    (hP : ∀ y, Continuous (P y)) (z : Fin d → ℝ) :
    Continuous (fun t => evalBox (fun y => P y t) z) :=
  continuous_finsetSum Finset.univ fun y _ => (hP y).mul continuous_const

private lemma evalBox_deriv {d : ℕ} (P Q : (Fin d → s) → ℝ → ℂ)
    (h : ∀ y t, HasDerivAt (P y) (Q y t) t) (z : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun r => evalBox (fun y => P y r) z) (evalBox (fun y => Q y t) z) t := by
  unfold evalBox
  exact HasDerivAt.fun_sum fun y _ => (h y t).mul_const _

private lemma evalBox_cons {d : ℕ} (u : (Fin (d+1) → s) → ℂ) (z : Fin (d+1) → ℝ) :
    evalBox u z =
      evalBox (fun y => poly s (extend (fun a => u (Fin.cons a y))) (z 0)) (Fin.tail z) := by
  unfold evalBox
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ↥s)).sum_comp _, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [poly]
  rw [← Finset.sum_coe_sort s, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.tail, extend, dite_eq_left (Subtype.property _), mul_assoc]

set_option maxHeartbeats 900000 in
/-- The grid sampling inequality in any dimension, including coincident samples.
The occupancy bound is real-valued to permit estimates in terms of height. -/
theorem grid_sampling (hN : 0 < N) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (d : ℕ) (T : Finset ι) (p : ι → Fin d → ℝ)
    (tag : ι → Fin d → ℕ)
    (hlt : ∀ i ∈ T, ∀ j, tag i j < N)
    (hloc : ∀ i ∈ T, ∀ j, p i j ∈ Set.Icc ((tag i j : ℝ)/N) (((tag i j : ℝ)+1)/N))
    (hcount : ∀ z, ((T.filter fun i => tag i = z).card : ℝ) ≤ C)
    (u : (Fin d → s) → ℂ) :
    (∑ i ∈ T, ‖evalBox u (p i)‖^2) ≤ C * ((N:ℝ)*(2+(2*π)^2))^d * ∑ y, ‖u y‖^2 := by
  induction d generalizing T with
  | zero =>
    let a : Fin 0 → s := Fin.elim0
    have hc : (T.card : ℝ) ≤ C := by
      have ht : ∀ i, tag i = Fin.elim0 := fun _ => Subsingleton.elim _ _
      simpa [ht] using hcount Fin.elim0
    simp only [evalBox, Fintype.sum_subsingleton _ a, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one, pow_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  | succ d ih =>
    let R := C * ((N:ℝ)*(2+(2*π)^2))^d
    have hR : 0 ≤ R := by unfold R; positivity
    let S (j : ℕ) := T.filter fun i => tag i 0 = j
    let z (i : ι) := Fin.tail (p i)
    let v (y : Fin d → s) (a : s) := u (Fin.cons a y)
    let P (y : Fin d → s) := poly s (extend (v y))
    let Q (y : Fin d → s) := poly s (derivCoeff (extend (v y)))
    let F (i : ι) (t : ℝ) := evalBox (fun y => P y t) (z i)
    let G (i : ι) (t : ℝ) := evalBox (fun y => Q y t) (z i)
    have hP (y) : Continuous (P y) := poly_continuous _ _
    have hQ (y) : Continuous (Q y) := poly_continuous _ _
    have hF (i) : Continuous (F i) := evalBox_continuous P hP (z i)
    have hG (i) : Continuous (G i) := evalBox_continuous Q hQ (z i)
    have hd (i t) : HasDerivAt (F i) (G i t) t :=
      evalBox_deriv P Q (fun _ => poly_deriv _ _) (z i) t
    have tail (j) (w : (Fin d → s) → ℂ) :
        (∑ i ∈ S j, ‖evalBox w (z i)‖^2) ≤ R * ∑ y, ‖w y‖^2 := by
      refine ih (S j) z (fun i => Fin.tail (tag i)) ?_ ?_ ?_ w
      · exact fun i hi l => hlt i (Finset.mem_filter.mp hi).1 l.succ
      · exact fun i hi l => hloc i (Finset.mem_filter.mp hi).1 l.succ
      intro b
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hcount (Fin.cons j b))
      intro i hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, by rw [← hj, ← hb, Fin.cons_self_tail]⟩
    let g (t : ℝ) := R * ∑ y, energy N (P y) (Q y) t
    have hen (y) : Continuous (energy N (P y) (Q y)) := continuous_energy (hP y) (hQ y)
    have hg : Continuous g :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun y _ => hen y)
    have henv (j : ℕ) (t : ℝ) : (∑ i ∈ S j, energy N (F i) (G i) t) ≤ g t := by
      unfold energy g
      simp only [energy, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add R,mul_left_comm R (2*(N:ℝ)),mul_left_comm R (N:ℝ)⁻¹]
      exact add_le_add (mul_le_mul_of_nonneg_left (tail j (fun y => P y t)) (by positivity))
        (mul_le_mul_of_nonneg_left (tail j (fun y => Q y t)) (by positivity))
    have he (i) : evalBox u (p i) = F i (p i 0) := evalBox_cons u (p i)
    simp_rw [he]
    apply le_trans (sample_step T (fun i => p i 0) (fun i => tag i 0) hN
      (fun i hi => hlt i hi 0) (fun i hi => hloc i hi 0) F G hF hG hd g hg henv)
    unfold g
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (f := fun y => energy N (P y) (Q y))
        (fun y _ => (hen y).intervalIntegrable _ _)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun y _ => line_integral hN hs (v y)) hR)
    rw [← Finset.mul_sum, pow_succ _ d, ← mul_assoc C, mul_assoc (C*_),
      ← (Fin.consEquiv (fun _ : Fin (d + 1) => ↥s)).sum_comp (fun y => ‖u y‖^2),
      Fintype.sum_prod_type, Finset.sum_comm]
    exact le_rfl

end FiniteBorsuk.Hurwitz
