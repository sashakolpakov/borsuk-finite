import FiniteBorsuk.HeightArcMinor

/-!
Separation of the denominator group for primes outside the sieve.
For coprime m and e, the reduced centers with denominator e q₀,
q₀ ∣ m, are in bijection with the product of the complete m group
and the centers of exact order e. We prove the bijection using the
order of the complex roots, so there is no choice of CRT inverses.
-/

noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount Configuration
open scoped Classical
variable {m e : ℕ}

def exactOrder (e : ℕ) := (centers e).filter (fun r => r.val.den = e)

def outside (m e : ℕ) := (centers (m*e)).filter (fun r => e ∣ r.val.den)

theorem mem_outside (hm : 0 < m) (he : 0 < e) (r : Center) :
    r ∈ outside m e ↔ ∃ q₀, q₀ ∣ m ∧ r.val.den = e*q₀ := by
  rw [outside, Finset.mem_filter, mem_centers (Nat.mul_pos hm he), Nat.mul_comm m e]
  constructor
  · rintro ⟨h, q₀, hq⟩
    rw [hq] at h
    exact ⟨q₀,Nat.dvd_of_mul_dvd_mul_left he h,hq⟩
  · rintro ⟨q₀,hq,g⟩
    rw [g]
    exact ⟨Nat.mul_dvd_mul_left _ hq,dvd_mul_right _ _⟩

private theorem pos_order (p : Center × Center) :
    0 < orderOf (angle p.1 * angle p.2) := by
  apply Nat.pos_of_dvd_of_pos (Commute.all (angle p.1) (angle p.2)).orderOf_mul_dvd_mul_orderOf
  rw [angle_order,angle_order]
  exact Nat.mul_pos p.1.val.den_pos p.2.val.den_pos

def combine (p : Center × Center) : Center :=
  (exists_angle _ (pos_order p)).choose

theorem combine_angle (p : Center × Center) :
    angle (combine p) = angle p.1 * angle p.2 :=
  (exists_angle _ (pos_order p)).choose_spec

private theorem combine_order {p : Center × Center}
    (cop : p.1.val.den.Coprime p.2.val.den) :
    (combine p).val.den = p.1.val.den * p.2.val.den := by
  rw [← angle_order,combine_angle,
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,angle_order,angle_order]
  rwa [angle_order,angle_order]

private theorem power_one (hm : 0 < m) {r : Center} (hr : r ∈ centers m) :
    angle r ^ m = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one,angle_order]
  exact (mem_centers hm _).mp hr

theorem combine_inj (hm : 0 < m) (he : 0 < e) (cop : m.Coprime e) :
    Set.InjOn combine (↑(centers m ×ˢ centers e) : Set (Center × Center)) := by
  intro p hp q hq eq
  obtain ⟨a,b⟩ := Finset.mem_product.mp hp
  obtain ⟨c,d⟩ := Finset.mem_product.mp hq
  have mul := congrArg angle eq
  rw [combine_angle,combine_angle] at mul
  have ratio : angle p.1 / angle q.1 = angle q.2 / angle p.2 := by
    rw [div_eq_div_iff (angle_ne_zero _) (angle_ne_zero _), mul, mul_comm]
  have f : orderOf (angle p.1 / angle q.1) ∣ m := by
    rw [orderOf_dvd_iff_pow_eq_one,div_pow,power_one hm a,power_one hm c,div_one]
  have g : orderOf (angle p.1 / angle q.1) ∣ e := by
    rw [ratio,orderOf_dvd_iff_pow_eq_one,div_pow,power_one he d,power_one he b,div_one]
  have s := Nat.dvd_gcd f g
  rw [cop.gcd_eq_one] at s
  have t := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one s)
  have t' := (div_eq_one_iff_eq (angle_ne_zero _)).mp t
  rw [t'] at mul
  exact Prod.ext (angle_injective t') (angle_injective (mul_left_cancel₀ (angle_ne_zero _) mul))

theorem combine_all (hm : 0 < m) (he : 0 < e) (cop : m.Coprime e) :
    (centers m ×ˢ centers e).image combine = centers (m*e) := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨a,b⟩ := Finset.mem_product.mp hp
    have da := (mem_centers hm _).mp a
    have db := (mem_centers he _).mp b
    rw [mem_centers (Nat.mul_pos hm he),
        combine_order ((cop.coprime_dvd_left da).coprime_dvd_right db)]
    exact Nat.mul_dvd_mul da db
  · rw [Finset.card_image_iff.mpr (combine_inj hm he cop),Finset.card_product,
        centers_card hm,centers_card he,centers_card (Nat.mul_pos hm he)]

theorem combine_outside (hm : 0 < m) (he : 0 < e) (cop : m.Coprime e) :
    outside m e = (centers m ×ˢ exactOrder e).image combine := by
  rw [outside,← combine_all hm he cop,Finset.filter_image,exactOrder,
    ← Finset.filter_product_right]
  apply congrArg (Finset.image combine)
  apply Finset.filter_congr
  intro p hp
  obtain ⟨a,b⟩ := Finset.mem_product.mp hp
  have da := (mem_centers hm _).mp a
  have db := (mem_centers he _).mp b
  have c := cop.coprime_dvd_left da
  rw [combine_order (c.coprime_dvd_right db),c.symm.dvd_mul_left]
  exact ⟨fun h => Nat.dvd_antisymm db h,fun h => h ▸ dvd_refl _⟩

theorem outside_sum (hm : 0 < m) (he : 0 < e) (cop : m.Coprime e) (n : ℤ) :
    (∑ r ∈ outside m e, Sampling.wave n (r.val : ℝ)) =
      (Prefix.indicator m ((m : ℤ) ∣ n) : ℂ) *
        ∑ r ∈ exactOrder e, Sampling.wave n (r.val : ℝ) := by
  have sub : centers m ×ˢ exactOrder e ⊆ centers m ×ˢ centers e := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨a,(Finset.mem_filter.mp b).1⟩
  rw [combine_outside hm he cop, Finset.sum_image ((combine_inj hm he cop).mono sub),
    ← complete_sum hm, Finset.sum_product, Finset.sum_mul_sum]
  simp only [center_wave,combine_angle,mul_zpow]

open SieveData

theorem outside_kernel {i : ℕ} {x y : Vector9} (hi : i < 16)
    (he : 0 < e) (cop : e.Coprime M) (o z t : Prefix.Param)
    (hx : Prefix.Cong M x (Paper.prefixChart (Prefix.plus o (J^i) z)))
    (hy : Prefix.Cong M y (Paper.prefixChart (Prefix.plus o (J^i) t))) :
    (∑ r ∈ outside ((J^i)^2 * J) e, Sampling.wave (dot x y) (r.val : ℝ)) =
      (((J^i)^2 * Paper.prefixKernel z t : ℕ) : ℂ) *
        ∑ r ∈ exactOrder e, Sampling.wave (dot x y) (r.val : ℝ) := by
  have d : (J^i)^2 * J ∣ M := modulus.symm ▸ (Scales.prefix_nested J hi).2.2
  rw [outside_sum (Nat.pos_of_dvd_of_pos d Paper.prefix_modulus_pos) he
    (cop.symm.coprime_dvd_left d), Paper.kernel_weight hi o z t hx hy]

end FiniteBorsuk.HeightArc
