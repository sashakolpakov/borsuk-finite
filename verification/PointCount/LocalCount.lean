import PointCount.Scales

/-!
The local counting argument after the analytic estimates in §7.3.

Write a = 1/s and D = 1/ρ. The unit of the normalized count and all its
errors is R²s¹⁷. In this unit the actual count E is D²R¹²a¹⁷E/N¹⁶.
The inequalities supplied by the analytic argument are collected in
`Estimates`. This file checks the decimal budgets, combines the groups
and converts the resulting lower bound to a natural-number inequality.
-/

namespace PointCount.LocalCount
open Selection

/-- T = 10^680000 has an integral square root. Keeping this square root
as the parameter avoids fractional exponents in three error estimates. -/
def rootT : Nat := pow10 340000

private theorem sq (k : Nat) : (pow10 k)^2 = pow10 (k*2) :=
  (Nat.pow_mul 10 k 2).symm

theorem square_rootT : rootT^2 = pow10 680000 := by
  unfold rootT
  exact sq 340000

def minorCost (M R a : Nat) := 128 * pow10 21 * M^2 * R^5 * a
def gridCost (M a : Nat) := 6000 * a^5 * M^2 * rootT^8
def tailCost (R : Nat) := 6400 * R^5

/-- The first error in the comparison of the grid at Me with that at M,
after putting W = 10¹⁰a² and dividing by λs¹⁷. The denominator is N. -/
def compareCost (M a : Nat) := 2000 * pow10 20 * a^3 * M^2

private theorem ten_pos (i : Nat) : 0 < pow10 i := Nat.pow_pos (by decide)

private theorem product {x y m n : Nat} (hx : x ≤ pow10 m) (hy : y ≤ pow10 n) :
    x * y ≤ pow10 (m+n) := by
  exact Nat.le_trans (Nat.mul_le_mul hx hy) (Nat.le_of_eq (Nat.pow_add 10 m n).symm)

private theorem raiseTo {x m : Nat} (hx : x ≤ pow10 m) (i : Nat) :
    x^i ≤ pow10 (m*i) :=
  Nat.le_trans (Nat.pow_le_pow_left hx i) (Nat.le_of_eq (Nat.pow_mul 10 m i).symm)

private theorem power_le {m n : Nat} (h : m ≤ n) :
    pow10 m ≤ pow10 n := Nat.pow_le_pow_right (by decide) h

private theorem to_power {x a m i : Nat} (hx : x ≤ pow10 a) (ha : a ≤ m*i) :
    x ≤ (pow10 m)^i :=
  Nat.le_trans (Nat.le_trans hx (power_le ha)) (Nat.le_of_eq (Nat.pow_mul 10 m i))

private theorem ten (i : Nat) : pow10 i ≤ pow10 i := Nat.le_refl _

variable {M R a N D E : Nat}

/-- Uniformly on all sixteen scales, each of the three errors is at most
10⁻²⁶ in the local unit. The last inequality bounds grid comparison. -/
theorem decimal_bounds (hM : M ≤ pow10 160000) (hR : R ≤ pow10 72000)
    (ha : a ≤ pow10 950000) (hN : pow10 4000000 ≤ N) :
    pow10 26 * minorCost M R a ≤ rootT^5 ∧
    pow10 26 * gridCost M a ≤ N^2 ∧
    pow10 26 * tailCost R ≤ rootT^3 ∧
    pow10 26 * compareCost M a ≤ N := by
  have minor := product (ten 26) (product (product (product
    (product (by decide : 128 ≤ pow10 3) (ten 21)) (raiseTo hM 2)) (raiseTo hR 5)) ha)
  have grid := product (ten 26) (product (product (product
    (by decide : 6000 ≤ pow10 4) (raiseTo ha 5)) (raiseTo hM 2)) (raiseTo (ten 340000) 8))
  have tail := product (ten 26) (product (by decide : 6400 ≤ pow10 4) (raiseTo hR 5))
  have compare := product (ten 26) (product (product
    (product (by decide : 2000 ≤ pow10 4) (ten 20)) (raiseTo ha 3)) (raiseTo hM 2))
  unfold minorCost gridCost tailCost compareCost rootT
  exact ⟨to_power (m := 340000) (i := 5) minor (by decide),
    Nat.le_trans (to_power (m := 4000000) (i := 2) grid (by decide))
      (Nat.pow_le_pow_left hN 2),
    to_power (m := 340000) (i := 3) tail (by decide),
    Nat.le_trans (Nat.le_trans compare (power_le (n := 4000000) (by decide))) hN⟩

/-- Terms in the decomposition. The principal contribution is P/s¹⁷.
The peak bounds every Pₑ/s¹⁷ in the outside-prime groups. The two small
remainders omit their common multiplicative constant 80 · 128. -/
structure Terms (K : Type) where
  lam : K
  principal : K
  peak : K
  outside : K
  largeOrder : K
  extraPower : K
  minor : K
  grid : K
  tail : K
  normalized : K

open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- Scaled hypotheses from the local Fourier and incidence estimates.

* The principal estimate uses ε = 10⁻⁶ and h/s² = 10⁻¹⁵.
* The outside-prime estimate is squared after the integral comparison
  ∑ e^(-7/2) ≤ 1/(5 · 2999^(5/2)). Its peak is still to be compared to P.
* The two residual sums have bounds (2/3) M^(-3/2) and
  2 · 430 · (10¹¹)^(-5/2), recorded by squaring.
* All three integration errors and the grid comparison retain their
  original scale dependence. In the second error the factor 1/R² ≤ 1
  has already been discarded.
-/
structure Estimates (M R a N D E : Nat) (b : Terms K) : Prop where
  mass : 1 / 2 ≤ b.lam
  principal : b.lam * ((5 / 1000) * (3 / 1000) * 3 * (1 / 1000000)^2 -
    4000 * (1 / 10^15) * (1 / 1000000)) ≤ b.principal
  comparison : (N : K) * (b.peak - b.principal - b.lam * (100 / 10^35)) ≤
    (compareCost M a : K) * b.lam
  outside : 25 * 2999^5 * b.outside^2 ≤ 80 * b.lam * b.peak
  largeOrder : 9 * (↑(M^3) : K) * b.largeOrder^2 ≤ 4
  extraPower : 10^55 * b.extraPower^2 ≤ (2*430)^2
  minor : (↑(rootT^5) : K) * b.minor ≤ (minorCost M R a : K)
  grid : (↑(N^2) : K) * b.grid ≤ (gridCost M a : K)
  tail : (↑(rootT^3) : K) * b.tail ≤ (tailCost R : K)
  groups : b.principal ≤ b.normalized + b.outside +
    80 * 128 * (b.largeOrder + b.extraPower) + (b.minor + b.grid + b.tail)
  count : (↑(N^16) : K) * b.normalized ≤ ↑(D^2 * R^12 * a^17 * E)

def Inputs (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (M R a N D E : Nat) : Prop :=
  ∃ b : Terms K, Estimates M R a N D E b

private theorem scaled_cost {A B : Nat} {x t : K} (pos : 0 < B)
    (small : pow10 26 * A ≤ B) (ht : 0 ≤ t) (hx : (B : K)*x ≤ (A : K)*t) :
    x ≤ t / 10^26 := by
  have bp : 0 < (B : K) := OrderedRing.pos_natCast_of_pos _ pos
  have hs : (↑(pow10 26 * A) : K) ≤ ↑B := OrderedRing.natCast_le_natCast_of_le _ _ small
  rw [Semiring.natCast_mul, pow10, Semiring.natCast_pow] at hs
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hs ht
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left bp).mp
  grind

private theorem unit_cost {A B : Nat} {x : K} (pos : 0 < B)
    (small : pow10 26 * A ≤ B) (hx : (B : K)*x ≤ (A : K)) :
    x ≤ 1 / 10^26 :=
  scaled_cost pos small (by grind) (by rw [Semiring.mul_one]; exact hx)

private theorem principal_lower {w P : K} (mass : 1/2 ≤ w)
    (h : w * ((5/1000) * (3/1000) * 3 * (1/1000000)^2 -
      4000 * (1/10^15) * (1/1000000)) ≤ P) :
    (4 / 10^17) * w ≤ P := by
  grind

private theorem outside_cost {w P Q X : K} (mass : 1/2 ≤ w)
    (principal : (4 / 10^17) * w ≤ P)
    (comparison : Q - P - w * (100 / 10^35) ≤ w / 10^26)
    (cost : 25 * 2999^5 * X^2 ≤ 80 * w * Q) :
    X ≤ (82 / 100) * P := by
  have peak : Q ≤ 2 * P := by grind
  have a := OrderedRing.mul_le_mul_of_nonneg_left peak (show 0 ≤ w by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_right principal (show 0 ≤ P by grind)
  have bound : 25 * 2999^5 * X^2 ≤ (2 * 10^9)^2 * P^2 := by grind
  apply Classical.byContradiction
  intro bad
  have h := OrderedRing.mul_pos (show 0 < X - (82 / 100) * P by grind)
    (show 0 < X + (82 / 100) * P by grind)
  have pp := OrderedRing.mul_nonneg (show 0 ≤ P by grind) (show 0 ≤ P by grind)
  grind

private theorem remainder_cost {x y : K} (hm : pow10 24 ≤ M)
    (a : 9 * (↑(M^3) : K) * x^2 ≤ 4)
    (b : 10^55 * y^2 ≤ (2*430)^2) :
    80 * 128 * (x + y) ≤ 1 / 10^19 := by
  have m3 : pow10 72 ≤ M^3 := by
    have cube (k : Nat) : pow10 (k*3) = (pow10 k)^3 := Nat.pow_mul 10 k 3
    rw [cube 24]
    exact Nat.pow_le_pow_left hm 3
  have mf : (↑(pow10 72) : K) ≤ ↑(M^3) := OrderedRing.natCast_le_natCast_of_le _ _ m3
  rw [pow10, Semiring.natCast_pow] at mf
  have xx : 0 ≤ x^2 := OrderedRing.sq_nonneg
  have ax := OrderedRing.mul_le_mul_of_nonneg_right mf xx
  have xl : x ≤ 1 / 10^36 := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < x - 1 / 10^36 by grind)
      (show 0 < x + 1 / 10^36 by grind)
    grind
  have yl : y ≤ 860 / 10^27 := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (show 0 < y - 860 / 10^27 by grind)
      (show 0 < y + 860 / 10^27 by grind)
    grind
  grind

private theorem export_count {n m : Nat} {x : K}
    (low : 1/10^18 ≤ x) (le : (n : K)*x ≤ ↑m) : n ≤ pow10 18 * m := by
  apply OrderedRing.le_of_natCast_le_natCast (R := K)
  rw [Semiring.natCast_mul, pow10, Semiring.natCast_pow]
  have := OrderedRing.mul_le_mul_of_nonneg_left low
    (show 0 ≤ (n : K) from OrderedRing.natCast_nonneg)
  grind

/-- Principal group minus the outside-prime groups, the remaining orders
and the integration errors. The loss in the last parenthesis is at most
3 · 10⁻²⁶, below the stated 10⁻²⁵. -/
private theorem combine (b : Terms K) (mass : 1/2 ≤ b.lam)
    (principal : (4/10^17)*b.lam ≤ b.principal)
    (outside : b.outside ≤ (82/100)*b.principal)
    (rest : 80*128*(b.largeOrder + b.extraPower) ≤ 1/10^19)
    (h₁ : b.minor ≤ 1/10^26) (h₂ : b.grid ≤ 1/10^26) (h₃ : b.tail ≤ 1/10^26)
    (balance : b.principal ≤ b.normalized + b.outside +
      80*128*(b.largeOrder + b.extraPower) + (b.minor + b.grid + b.tail)) :
    1/10^18 ≤ b.normalized := by
  grind

/-- One ordered local count. Instantiating E by the size of a rectangle
of perpendicular pairs gives the last inequality of the packing argument. -/
theorem count (h : Inputs K M R a N D E) (hm : pow10 24 ≤ M)
    (hM : M ≤ pow10 160000) (hR : R ≤ pow10 72000)
    (ha : a ≤ pow10 950000) (hN : pow10 4000000 ≤ N) :
    N^16 ≤ pow10 18 * D^2 * R^12 * a^17 * E := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨minor, grid, tail, comp⟩ := decimal_bounds hM hR ha hN
  have hn := Nat.lt_of_lt_of_le (ten_pos _) hN
  have ht : 0 < rootT := ten_pos 340000
  have principal := principal_lower hb.mass hb.principal
  have outside := outside_cost hb.mass principal
    (scaled_cost hn comp (show 0 ≤ b.lam by have := hb.mass; grind) hb.comparison) hb.outside
  have rest := remainder_cost hm hb.largeOrder hb.extraPower
  have norm := combine b hb.mass principal outside rest
    (unit_cost (Nat.pow_pos ht) minor hb.minor)
    (unit_cost (Nat.pow_pos hn) grid hb.grid)
    (unit_cost (Nat.pow_pos ht) tail hb.tail) hb.groups
  have done := export_count norm hb.count
  rwa [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at done

theorem count_scale {J i : Nat}
    (h : Inputs K (J^32) (J^i) (Scales.invS i) N D E)
    (lo : 10 ≤ J) (hi : J ≤ pow10 4730) (ii : i < 16) (hN : pow10 4000000 ≤ N) :
    N^16 ≤ pow10 18 * D^2 * (J^i)^12 * (Scales.invS i)^17 * E := by
  obtain ⟨hM, hR, ha, _⟩ := Scales.scale_bounds hi ii
  have hm : pow10 24 ≤ J^32 :=
    Nat.le_trans (power_le (by decide : 24 ≤ 32)) (Nat.pow_le_pow_left lo _)
  exact count h hm hM hR ha hN

/-! ## Arithmetic of the denominator groups

These statements are independent of the field estimates. The numerical
value of the largest power of each prime in J is not assumed below.
-/

/-- Order left after multiplying a reduced numerator by R². -/
def order (q R : Nat) := q / q.gcd (R^2)

/-- An elementary prime predicate for the divisor argument. -/
def Prime (p : Nat) := 1 < p ∧ ∀ t, t ∣ p → t = 1 ∨ t = p

private theorem prime_divisor {n : Nat} (h : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prime : Prime n
    · exact ⟨n, prime, Nat.dvd_refl _⟩
    have factor : ∃ t, t ∣ n ∧ t ≠ 1 ∧ t ≠ n := by
      apply Classical.byContradiction
      intro bad
      apply prime
      refine ⟨h, ?_⟩
      intro t ht
      by_cases he : t = 1
      · exact .inl he
      · exact .inr (Classical.byContradiction fun hn => bad ⟨t,ht,he,hn⟩)
    obtain ⟨t, ht, ne, small⟩ := factor
    have pos := Nat.pos_of_dvd_of_pos ht (show 0 < n by omega)
    have le := Nat.le_of_dvd (show 0 < n by omega) ht
    obtain ⟨p, hp, dp⟩ := ih t (by omega) (by omega)
    exact ⟨p,hp,Nat.dvd_trans dp ht⟩

private theorem extra_power {d J p : Nat} (h : p ∣ d / d.gcd J)
    (k : Nat) (hk : p^k ∣ J) : p^(k+1) ∣ d := by
  induction k with
  | zero =>
    rw [Nat.pow_one]
    exact Nat.dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  | succ k ih =>
    have g := Nat.dvd_gcd (ih (Nat.pow_dvd_of_le_of_pow_dvd (Nat.le_succ k) hk)) hk
    have hmul := Nat.mul_dvd_mul g h
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hmul
    rw [Nat.pow_succ p (k+1)]
    exact hmul

/-- Every denominator belongs to a principal or outside-prime group, has
large reduced order, or carries a higher power of a sieve prime. In the
last case choose k to be the exponent of p in J. The case e = 1 is the
principal group. -/
theorem split_denominator (J R q : Nat) (hq : 0 < q) :
    (∃ e q₀, 0 < e ∧ e ≤ J^32 ∧ e.gcd (J^32) = 1 ∧ q₀ ∣ R^2 * J ∧ q = e * q₀) ∨
    J^32 < order q R ∨
    ∃ p, Prime p ∧ p ∣ J ∧ ∀ k : Nat, p^k ∣ J → p^(k+1) ∣ order q R := by
  let d := order q R
  let e := d / d.gcd J
  have hd : 0 < d := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have he : 0 < e := Nat.div_pos (Nat.gcd_le_left _ hd) (Nat.gcd_pos_of_pos_left _ hd)
  by_cases big : J^32 < d
  · exact .inr (.inl big)
  by_cases cop : e.gcd J = 1
  · left
    refine ⟨e, d.gcd J * q.gcd (R^2), he,
      Nat.le_trans (Nat.div_le_self d _) (Nat.le_of_not_lt big),
      Nat.gcd_pow_right_of_gcd_eq_one cop, ?_, ?_⟩
    · rw [Nat.mul_comm]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    · rw [← Nat.mul_assoc, show e * d.gcd J = d from
        Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q (R^2))).symm
  · have pos := Nat.gcd_pos_of_pos_left J he
    obtain ⟨p, hp, h⟩ := prime_divisor (show 1 < e.gcd J by omega)
    have pe := Nat.dvd_trans h (Nat.gcd_dvd_left e J)
    exact .inr (.inr ⟨p, hp, Nat.dvd_trans h (Nat.gcd_dvd_right _ _), extra_power pe⟩)

/-- All denominators of one group use a common mesh. The factors are
unique and the entire group lies below the truncation T. Here q₀ divides
M since R²J divides M by `Scales.prefix_nested`. -/
theorem group_grid {e q₀ : Nat} (hm : 0 < M) (hM : M ≤ pow10 160000)
    (he : e ≤ M) (cop : e.gcd M = 1) (h₀ : q₀ ∣ M) :
    M.gcd (e*q₀) = q₀ ∧ (e*q₀)/q₀ = e ∧
    M.lcm (e*q₀) = M*e ∧ e*q₀ < pow10 680000 := by
  have pos := Nat.pos_of_dvd_of_pos h₀ hm
  have hg : M.gcd (e*q₀) = q₀ := by
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (by rw [Nat.gcd_comm]; exact cop),
      Nat.gcd_eq_right h₀]
  refine ⟨hg, Nat.mul_div_cancel e pos, ?_, ?_⟩
  · rw [Nat.lcm_eq_mul_div, hg, ← Nat.mul_assoc, Nat.mul_div_cancel _ pos]
  · have le := product (Nat.le_trans he hM) (Nat.le_trans (Nat.le_of_dvd hm h₀) hM)
    have lt (x y : Nat) (h : x < y) : pow10 x < pow10 y :=
      Nat.pow_lt_pow_right (by decide) h
    exact Nat.lt_of_le_of_lt le (lt _ _ (by decide))

private theorem reduced_dvd {q : Nat} (hq : 0 < q) (a x : Nat) :
    q / q.gcd a ∣ x ↔ q ∣ a*x := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  constructor
  · intro h
    have m := Nat.mul_dvd_mul (Nat.dvd_refl (q.gcd a)) h
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at m
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a hq)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- Reduction at 4R² may be done in two steps. The reduced order divides
the number of available residues after fixing the prefix. -/
theorem kernel_order {q R l : Nat} (hq : 0 < q) (hr : R ∣ l) (hql : q ∣ l) :
    order q R / (order q R).gcd 4 = q / q.gcd (4*R^2) ∧
    q / q.gcd (4*R^2) ∣ l/R ∧ order q R ≤ 4 * (q / q.gcd (4*R^2)) := by
  have hd : 0 < order q R := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have iff (x : Nat) :
      order q R / (order q R).gcd 4 ∣ x ↔ q / q.gcd (4*R^2) ∣ x := by
    rw [reduced_dvd hd, order, reduced_dvd hq, reduced_dvd hq,
      ← Nat.mul_assoc, Nat.mul_comm _ 4]
  have eq := Nat.dvd_antisymm ((iff _).mpr (Nat.dvd_refl _)) ((iff _).mp (Nat.dvd_refl _))
  refine ⟨eq, ?_, ?_⟩
  · rw [reduced_dvd hq, Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc,
      Nat.mul_div_cancel' hr]
    exact Nat.dvd_trans hql (Nat.dvd_trans (Nat.dvd_mul_left _ R) (Nat.dvd_mul_left _ 4))
  · rw [← eq]
    have le := Nat.le_of_dvd (show 0 < 4 by decide) (Nat.gcd_dvd_right (order q R) 4)
    have h := Nat.mul_le_mul_right (order q R / (order q R).gcd 4) le
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h

/-- Separation of the retained arcs and the covering-width check, with
the bounds 2N/a ≤ D₀ ≤ 3N/a on the rounded box parameter supplied. -/
theorem arc_room {d₀ : Nat} (ha : a ≤ pow10 950000) (hN : pow10 4000000 ≤ N)
    (lo : 2*N ≤ a*d₀) (hi : a*d₀ ≤ 3*N) :
    pow10 680000 ≤ d₀ ∧ a^2*d₀*pow10 680000 ≤ N^2 ∧
    2*(pow10 680000)^2*a^2 < N^2 := by
  have cmp : 3 * (a * pow10 680000) ≤ N :=
    Nat.le_trans (product (by decide : 3 ≤ pow10 1) (product ha (ten 680000)))
      (Nat.le_trans (power_le (by decide : 1+(950000+680000) ≤ 4000000)) hN)
  have pn := Nat.lt_of_lt_of_le (ten_pos _) hN
  have pa : 0 < a := by
    by_cases z : a = 0
    · rw [z, Nat.zero_mul] at lo
      omega
    · omega
  have pt := ten_pos 680000
  generalize pow10 680000 = t at cmp pt ⊢
  refine ⟨Nat.le_of_mul_le_mul_left (by omega) pa, ?_, ?_⟩
  · calc
      a^2*d₀*t = (a*d₀)*(a*t) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (3*N)*(a*t) := Nat.mul_le_mul_right _ hi
      _ = N*(3*(a*t)) := by ac_rfl
      _ ≤ N^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ cmp
  · have h := Nat.pow_le_pow_left cmp 2
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_comm (a^2)] at h
    rw [Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (by decide : 2 < 3^2) (Nat.mul_pos (Nat.pow_pos pt) (Nat.pow_pos pa))) h

end PointCount.LocalCount
