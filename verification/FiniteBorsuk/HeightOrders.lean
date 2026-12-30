import FiniteBorsuk.HeightArcSeven
import FiniteBorsuk.HeightArcScaled

/-!
Arithmetic orders after multiplication by R². Only the upper bound
R²d for the number of fractions of reduced order d is used, so it
suffices to embed that fiber into the complete character group.
-/
noncomputable section
open scoped Classical
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc

def orderR (R : ℕ) (r : Center) := r.val.den / r.val.den.gcd (R^2)

theorem orderR_pos (R : ℕ) (r : Center) : 0 < orderR R r :=
  Nat.div_pos (Nat.gcd_le_left _ r.val.den_pos) (Nat.gcd_pos_of_pos_left _ r.val.den_pos)

theorem partial_dvd {q m n : ℕ} (hq : 0 < q) :
    q / q.gcd m ∣ n ↔ q ∣ m*n := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  constructor
  · intro h
    have e := Nat.mul_dvd_mul (dvd_refl (q.gcd m)) h
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at e
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left m hq)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem orderR_dvd (R : ℕ) (r : Center) (n : ℕ) :
    orderR R r ∣ n ↔ r.val.den ∣ R^2*n := partial_dvd r.val.den_pos

theorem orderR_le (R : ℕ) (r : Center) : orderR R r ≤ 4 * reduced r R := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (reduced_pos r R))
  rw [orderR_dvd,← Nat.mul_assoc,Nat.mul_comm (R^2) 4,← partial_dvd r.val.den_pos]
  exact dvd_refl _

theorem orderR_card {R d : ℕ} (hR : 0 < R) (hd : 0 < d) (G : Finset Center) :
    (G.filter (fun r => orderR R r = d)).card ≤ R^2 * d := by
  have h : 0 < R^2*d := Nat.mul_pos (Nat.pow_pos hR) hd
  refine le_trans (Finset.card_le_card (t := centers (R^2*d)) ?_) (centers_card h).le
  intro r hr
  rw [mem_centers h,← orderR_dvd,(Finset.mem_filter.mp hr).2]

theorem order_decay {R : ℕ} (r : Center) :
    1 / Real.sqrt ((reduced r R:ℝ)^7) ≤ 128 / Real.sqrt ((orderR R r:ℝ)^7) := by
  have h := reduced_pos r R
  have hd := orderR_pos R r
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have le : (orderR R r:ℝ) ≤ 4 * (reduced r R:ℝ) := by exact_mod_cast orderR_le R r
  exact (pow_le_pow_left₀ (by positivity) le 7).trans_eq (by ring)

theorem order_weight {d : ℕ} (hd : 0 < d) :
    (d:ℝ) * (1 / Real.sqrt ((d:ℝ)^7)) = 1 / Real.sqrt ((d:ℝ)^5) := by
  rw [show 7 = 2+5 from rfl,pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

theorem order_sum {R : ℕ} (hR : 0 < R) (G : Finset Center) :
    (∑ r ∈ G, 1 / Real.sqrt ((orderR R r:ℝ)^7)) ≤
      (R:ℝ)^2 * ∑ d ∈ G.image (orderR R), 1 / Real.sqrt ((d:ℝ)^5) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := G) (t := G.image (orderR R))
    (g := orderR R) (fun r hr => Finset.mem_image_of_mem _ hr)
    (fun d => 1 / Real.sqrt ((d:ℝ)^7)),Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have dp : 0 < d := by
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hd
    exact orderR_pos _ _
  rw [Finset.sum_const,nsmul_eq_mul,← order_weight dp,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast orderR_card hR dp G

end FiniteBorsuk.HeightArc
