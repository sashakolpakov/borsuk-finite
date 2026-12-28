module

public import FiniteBorsuk.HurwitzHeight

/-!
# Uniform arithmetic summability down to quaternionic rank five

The bound after taking square roots of the two residue densities has the
factor 3^ω(q) c √q. We absorb the prime factor cost with the fixed exponent
1/4 on q, or 1/2 on the denominator height. The final comparison on the
dyadic shell of height 2^j is geometric with ratio 1/√2.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Quaternion Classical

/-- The product over primes ≥ M is at most q, while fewer than M
smaller primes can occur. -/
theorem prime_factor_cost {q M : ℕ} (hq : 0 < q) (hM : 1 ≤ M) :
    M ^ q.primeFactors.card ≤ M^M * q := by
  let small := q.primeFactors.filter (· < M)
  let large := q.primeFactors.filter (fun p => ¬p < M)
  have hsmall : small.card ≤ M := by
    have hsub : small ⊆ Finset.range M :=
      fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hlarge : (∏ p ∈ large, p) ≤ q := by
    apply Nat.le_of_dvd hq
    exact dvd_trans (Finset.prod_dvd_prod_of_subset large q.primeFactors id
      (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd q)
  calc
    _ = (∏ _p ∈ small, M) * ∏ _p ∈ large, M := by
      unfold small large
      rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const]
    _ ≤ M^M * q := by
      apply Nat.mul_le_mul
      · rw [Finset.prod_const]
        exact Nat.pow_le_pow_right (by omega) hsmall
      · exact (Finset.prod_le_prod (fun _ hp =>
          le_of_not_gt (Finset.mem_filter.mp hp).2)).trans hlarge

lemma shell_prime_cost {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 ≤ r)
    (hu : (q : ℝ) ≤ 8*r^2) :
    (3:ℝ)^q.primeFactors.card ≤ (2*3^81) * Real.sqrt r := by
  have h₀ := prime_factor_cost hq (by decide : 1 ≤ 81)
  have h₁ : (81:ℝ)^q.primeFactors.card ≤ (81:ℝ)^81 * q := by exact_mod_cast h₀
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  calc
    _ = (81:ℝ)^q.primeFactors.card := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    _ ≤ (81:ℝ)^81 * q := h₁
    _ ≤ (81:ℝ)^81 * (16*r^2) := by gcongr; nlinarith
    _ = _ := by
      rw [mul_pow, show (Real.sqrt r)^4 = r^2 by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hr]]
      ring

private def shell (x : ℝ) := Nat.log 2 ⌊x⌋₊

private lemma shell_spec {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^shell x ≤ x ∧ x < 2 * (2:ℝ)^shell x := by
  have hp : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff _).mpr hx
  have h₁ : (2:ℝ)^shell x ≤ ⌊x⌋₊ := by
    unfold shell
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  have h₂ : ⌊x⌋₊ + 1 ≤ 2 * 2^shell x := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact ⟨h₁.trans (Nat.floor_le (by linarith)),(Nat.lt_floor_add_one x).trans_le
    (by exact_mod_cast h₂)⟩

private lemma geom :
    Summable (fun j : ℕ => (Real.sqrt ((2:ℝ)^j))⁻¹) := by
  have h : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have h' := summable_geometric_of_lt_one (by positivity : 0 ≤ (Real.sqrt 2)⁻¹)
    (inv_lt_one_of_one_lt₀ h)
  apply h'.congr
  intro j
  rw [inv_pow]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul,mul_comm j 2,pow_mul,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]

namespace Family
variable {ι : Type*} (F : Family ι)

def q (i : ι) := order ((F.a i)⁻¹ * F.b i)

/-- Arithmetic part of the uniform majorant before estimating the number
of prime factors of the additive order. -/
def major (n : ℕ) (i : ι) : ℝ :=
  3^(F.q i).primeFactors.card * Real.sqrt (F.q i) * F.c i / ‖F.a i‖^(2*n)

lemma major_nonneg (n : ℕ) (i : ι) : 0 ≤ F.major n i := by
  unfold major
  positivity

private def primeConstant : ℝ := 6*3^81

private def boxConstant : ℝ := 12^4 * 24^4 * ∑' m : ℕ, ((m : ℝ)^3)⁻¹

private lemma major_point {n : ℕ} (hn : 5 ≤ n) (i : ι)
    {r : ℝ} (hr : 1 ≤ r) (hl : r ≤ ‖F.a i‖) (hu : ‖F.a i‖ < 2*r) :
    F.major n i ≤ (primeConstant * (Real.sqrt r)⁻¹ / r^8) * F.c i := by
  have hpos : 0 < r := by linarith
  have hq : 0 < F.q i ∧ (F.q i : ℝ) ≤ 2*‖F.a i‖^2 :=
    order_bound (F.integral_a i) (F.integral_b i) (F.nonzero i)
  have hq' : (F.q i : ℝ) ≤ 8*r^2 := by nlinarith [hq.2]
  have hp := shell_prime_cost hq.1 hpos.le hq'
  have hs : Real.sqrt (F.q i) ≤ 3*r := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hd : r^10 ≤ ‖F.a i‖^(2*n) :=
    (pow_le_pow_left₀ hpos.le hl _).trans (pow_le_pow_right₀ (F.height_ge_one i) (by omega))
  unfold major
  calc
    _ ≤ (2*3^81*Real.sqrt r) * (3*r) * F.c i / r^10 := by
      apply div_le_div₀ (by positivity) _ (by positivity) hd
      gcongr
    _ = _ := by
      unfold primeConstant
      have hsq := Real.sq_sqrt hpos.le
      have hspos := Real.sqrt_pos.mpr hpos
      field_simp
      ring_nf
      rw [hsq]
      ring

private theorem major_shell {n : ℕ} (hn : 5 ≤ n) (S : Finset ι)
    {r : ℝ} (hr : 1 ≤ r) (h : ∀ i ∈ S, r ≤ ‖F.a i‖ ∧ ‖F.a i‖ < 2*r) :
    ∑ i ∈ S, F.major n i ≤ (primeConstant * boxConstant) * (Real.sqrt r)⁻¹ := by
  have hpos : 0 < r := by linarith
  have hsum := F.count_weighted S hr fun i hi => (h i hi).2
  calc
    _ ≤ ∑ i ∈ S, (primeConstant * (Real.sqrt r)⁻¹ / r^8) * F.c i :=
      Finset.sum_le_sum fun i hi => F.major_point hn i hr (h i hi).1 (h i hi).2
    _ = (primeConstant * (Real.sqrt r)⁻¹ / r^8) * ∑ i ∈ S, (F.c i : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ (primeConstant * (Real.sqrt r)⁻¹ / r^8) * (boxConstant * r^8) :=
      mul_le_mul_of_nonneg_left hsum (by unfold primeConstant; positivity)
    _ = _ := by field_simp

/-- Absolute summability of the arithmetic majorant for every rank n ≥ 5,
over any family with distinct pairs and bounded representatives. -/
theorem summable_major {n : ℕ} (hn : 5 ≤ n) : Summable (F.major n) := by
  let C := primeConstant * boxConstant
  have hc : 0 ≤ C := by unfold C primeConstant boxConstant; positivity
  refine summable_of_sum_le (F.major_nonneg n)
    (c := C * (∑' j : ℕ, (Real.sqrt ((2:ℝ)^j))⁻¹)) ?_
  intro S
  let f (i : ι) := shell ‖F.a i‖
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f)
    (fun _ hi => Finset.mem_image_of_mem f hi)]
  calc
    _ ≤ ∑ j ∈ S.image f, C * (Real.sqrt ((2:ℝ)^j))⁻¹ := by
      refine Finset.sum_le_sum fun j _ => F.major_shell hn _ (one_le_pow₀ (by norm_num)) ?_
      intro i hi
      rw [← (Finset.mem_filter.mp hi).2]
      exact shell_spec (F.height_ge_one i)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom.sum_le_tsum _ (by intros; positivity)) hc

end Family
end FiniteBorsuk.Hurwitz
