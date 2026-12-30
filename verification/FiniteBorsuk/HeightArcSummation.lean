import FiniteBorsuk.HeightArcScaled
import FiniteBorsuk.HeightArcDecay

/-!
Summing the discarded arcs. On the discarded part the height
q(1+s²|t|) is at least max(q,T). A rescaled Cauchy kernel majorizes
the remaining t dependence and has exactly known integral. The two
ranges q≤T and q>T can then be summed by one telescoping bound.
-/
noncomputable section
open MeasureTheory
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc
open scoped Classical

def topQ (T q : ℕ) : ℝ := (max T q:ℕ)
def allowance (b : ℝ) (T q : ℕ) : ℝ :=
  b / ((q:ℝ)*(topQ T q)^3 * Real.sqrt (topQ T q))
def budget (b : ℝ) (q : ℕ) := b / ((q:ℝ)^2 * Real.sqrt q)

variable {T q D : ℕ} {b : ℝ}

theorem shell_bound {E : Type*} [SeminormedAddCommGroup E] (F : Center → E) (q : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ r : Center, r.val.den = q → ‖F r‖ ≤ b) :
    (∑ r ∈ exactOrder q, ‖F r‖) ≤ q*b := by
  calc
    _ ≤ ∑ _r ∈ exactOrder q, b :=
      Finset.sum_le_sum fun r hr => hf r ((mem_order q r).mp hr)
    _ = ((exactOrder q).card:ℝ)*b := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (order_card q)) hb

private theorem step (hb : 0 ≤ b) (hq : 0 < q) :
    b / (((q+1:ℕ):ℝ)^3 * Real.sqrt (q+1:ℕ)) ≤ budget b q - budget b (q+1) := by
  let a := (q:ℝ)
  have h : 0 < a := Nat.cast_pos.mpr hq
  unfold budget
  push_cast
  calc
    _ = b / ((a+1)^2*a*Real.sqrt (a+1)) * (a/(a+1)) := by field_simp; rfl
    _ ≤ b / ((a+1)^2*a*Real.sqrt (a+1)) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    _ = b / ((a+1)*a*Real.sqrt (a+1)) - b / ((a+1)^2 * Real.sqrt (a+1)) := by
      field_simp
      ring
    _ ≤ _ := by
      change _ ≤ b / (a^2 * Real.sqrt a) - b / ((a+1)^2 * Real.sqrt (a+1))
      refine sub_le_sub ?_ le_rfl
      rw [pow_two]
      gcongr <;> linarith

theorem sum_allowance {E : Type*} [SeminormedAddCommGroup E] (F : Center → E)
    (hT : 0 < T) (hD : T ≤ D) (hb : 0 ≤ b)
    (hf : ∀ r ∈ upTo D, ‖F r‖ ≤ allowance b T r.val.den) :
    ‖∑ r ∈ upTo D, F r‖ ≤ 2 * budget b T := by
  have e (q : ℕ) (hq : 0 < q) (hqD : q ≤ D) :
      (∑ r ∈ exactOrder q, ‖F r‖) ≤ b / ((topQ T q)^3 * Real.sqrt (topQ T q)) := by
    have h : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
    have h' : 0 < topQ T q := Nat.cast_pos.mpr (lt_max_of_lt_left hT)
    refine (shell_bound F q (b:=allowance b T q) (by unfold allowance; positivity) ?_).trans_eq ?_
    · intro r hr
      simpa only [hr] using hf r ((mem_upTo D r).mpr (hr.symm ▸ hqD))
    · unfold allowance
      field_simp
  have low (n : ℕ) (hn : n ≤ T) :
      (∑ r ∈ upTo n, ‖F r‖) ≤ n*(b / ((T:ℝ)^3 * Real.sqrt T)) := by
    induction n with
    | zero => simp [upTo_zero]
    | succ n ih =>
      rw [sum_succ,Nat.cast_succ,add_mul,one_mul]
      have en := e (n+1) (Nat.succ_pos _) (hn.trans hD)
      rw [topQ,max_eq_left hn] at en
      exact add_le_add (ih (Nat.le_of_succ_le hn)) en
  have hi (n : ℕ) (hn : T ≤ n) (hnD : n ≤ D) :
      (∑ r ∈ upTo n, ‖F r‖) ≤ 2 * budget b T - budget b n := by
    induction n,hn using Nat.le_induction with
    | base =>
      have h : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
      exact (low T le_rfl).trans_eq (by unfold budget; field_simp; ring)
    | succ n hn ih =>
      rw [sum_succ]
      have en := e (n+1) (Nat.succ_pos _) hnD
      rw [topQ,max_eq_right (Nat.le_succ_of_le hn)] at en
      refine (add_le_add (ih (Nat.le_of_succ_le hnD)) (en.trans (step hb (hT.trans_le hn)))).trans_eq ?_
      ring
  exact (norm_sum_le _ _).trans ((hi D hD le_rfl).trans
    (sub_le_self _ (by unfold budget; positivity)))

section Majorant
variable {a c d u v : ℝ}

/-- Cleared polynomial comparison so no nonintegral powers are
needed for the bound on these arcs. -/
theorem point_compare (ha : 0 < a) (had : a ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : d^9 * u^2 ≤ v^2) (hc : |c| ≤ d/a) :
    u ≤ (2*v/(a^4 * Real.sqrt a)) * (1 + c^2)⁻¹ := by
  have hd := ha.trans_le had
  have h1 : 1 ≤ d/a := (one_le_div ha).mpr had
  have e : 1+c^2 ≤ 2*(d/a)^2 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at h2
    nlinarith
  have h' : d^4 * Real.sqrt d * u ≤ v := by
    apply le_of_sq_le_sq _ hv
    rw [mul_pow,mul_pow,Real.sq_sqrt hd.le]
    convert h using 1
    ring
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  calc
    _ ≤ u * (2*(d/a)^2) * (a^4 * Real.sqrt a) := by gcongr
    _ = 2 * (a^2 * d^2 * Real.sqrt a * u) := by field_simp
    _ ≤ 2 * (d^2 * d^2 * Real.sqrt d * u) := by gcongr
    _ = 2 * (d^4 * Real.sqrt d * u) := by ring
    _ ≤ _ := by gcongr

end Majorant
end FiniteBorsuk.HeightArc
