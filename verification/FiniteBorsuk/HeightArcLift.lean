import FiniteBorsuk.HeightArcSeven
import PointCount.PrefixArcLift

/-!
Extend the actual sieve chart to every multiple L of M. For old
primes, the lift squares the modulus and is reduced as necessary.
At a new prime we use a four-square identity for p−1 to obtain a
hyperbolic pair with the two required chart units equal to 1. This
avoids any compatibility assumption on the modulus L. The conclusion
applies to the original sieve even if the new pair is not unique.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount PointCount.Prefix Configuration
open scoped Classical

private theorem merge_dvd {m p : ℕ} (h : m.Coprime p) {x : ℤ}
    (a : (m:ℤ) ∣ x) (b : (p:ℤ) ∣ x) : (m:ℤ)*p ∣ x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  apply h.mul_dvd_of_dvd_of_dvd
  · simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr a)
  · simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr b)

private theorem fresh {p : ℕ} (hp : 0 < p) :
    ∃ x y, Split p x y ∧ Basis p x y 1 1 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (p-1)
  have e := congrArg (fun t : ℕ => (t:ℤ)) h
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_sub hp,Nat.cast_one] at e
  exact fresh_frame _ _ _ _ _ e

private theorem merge_pair {m p : ℕ} (cop : m.Coprime p) (even : 2 ∣ m)
    {u v : Vector9} {w g : ℤ} (s : Strong m u v) (k : Basis m u v w g)
    (hp : 0 < p) :
    ∃ x y a b, Cong m x u ∧ Cong m y v ∧ Strong (↑m*↑p) x y ∧ Basis (↑m*↑p) x y a b := by
  obtain ⟨z,t,s',k'⟩ := fresh hp
  let f := fun a b : ℤ => a + m * m.gcdA p * (b-a)
  have h : (m:ℤ) * m.gcdA p + p * m.gcdB p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab,cop.gcd_eq_one,Nat.cast_one]
  have hm (a b : ℤ) : (m:ℤ) ∣ f a b - a :=
    ⟨m.gcdA p * (b-a),by unfold f;ring⟩
  have hq (a b : ℤ) : (p:ℤ) ∣ f a b - b :=
    ⟨m.gcdB p * (a-b),by unfold f;linear_combination (b-a)*h⟩
  let x := fun i => f (u i) (z i)
  let y := fun i => f (v i) (t i)
  have hx : Cong m x u := fun _ => hm _ _
  have hy : Cong m y v := fun _ => hm _ _
  have hz : Cong p x z := fun _ => hq _ _
  have ht : Cong p y t := fun _ => hq _ _
  have s₀ := s.transfer (by exact_mod_cast even) hx hy
  have s₁ := s'.transfer hz ht
  have k₀ := k.transfer hx hy (hm w 1) (hm g 1)
  have k₁ := k'.transfer hz ht (hq w 1) (hq g 1)
  have combined {r : ℤ} (a : 2*(m:ℤ) ∣ r) (b : (p:ℤ) ∣ r) :
      2*((m:ℤ)*p) ∣ r := by
    have c := (cop.coprime_dvd_left even).mul_left cop
    rw [← mul_assoc,show 2*(m:ℤ) = ↑(2*m:ℕ) by simp]
    exact merge_dvd c (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using a) b
  exact ⟨x,y,_,_,hx,hy,⟨combined s₀.normU s₁.nullU, combined s₀.normV s₁.nullV,
    merge_dvd cop s₀.pair s₁.pair⟩,
    merge_dvd cop k₀.unit k₁.unit,merge_dvd cop k₀.inv k₁.inv⟩

private theorem prime_step {m p : ℕ} (hp : p.Prime) (even : 2 ∣ m)
    {u v : Vector9} {w g : ℤ} (s : Strong m u v) (k : Basis m u v w g) :
    ∃ x y a b, Cong m x u ∧ Cong m y v ∧ Strong (↑m*↑p) x y ∧ Basis (↑m*↑p) x y a b := by
  rcases Nat.coprime_or_dvd_of_prime hp m with cop | old
  · exact merge_pair cop.symm even s k hp.pos
  · obtain ⟨x,y,a,b,hx,hy,hs,hk⟩ := s.square k
    have d := Int.mul_dvd_mul_left (m:ℤ) (Int.natCast_dvd_natCast.mpr old)
    exact ⟨x,y,a,b,hx,hy,hs.down d,hk.down d⟩

open SieveData

theorem lift_chart {L : ℕ} (hL : 0 < L) (d : M ∣ L) :
    ∃ x y a b, Strong L x y ∧ Basis L x y a b ∧
      ∀ z, Cong M (Prefix.chart x y a b z) (Paper.prefixChart z) := by
  have old : Strong M u v := ⟨norm_u,SieveData.chart.null,pairing⟩
  have ec : 2 ∣ M := ⟨Paper.halfM,Paper.prefix_double.symm⟩
  have f (k : ℕ) (hk : 0 < k) :
      ∃ x y a b, Cong M x u ∧ Cong M y v ∧ Strong (↑(M*k)) x y ∧ Basis (↑(M*k)) x y a b := by
    induction k using induction_on_primes with
    | zero => omega
    | one =>
      rw [mul_one]
      exact ⟨u,v,_,_,Cong.refl _ _,Cong.refl _ _,old,Paper.prefix_basis⟩
    | prime_mul p k hp ih =>
      have hd : M ∣ M*k := dvd_mul_right M k
      obtain ⟨x,y,a,b,hx,hy,s,basis⟩ := ih (Nat.pos_of_mul_pos_left hk)
      obtain ⟨X,Y,A,B,hX,hY,S,T⟩ := prime_step hp (ec.trans hd) s basis
      have dm := Int.natCast_dvd_natCast.mpr hd
      rw [mul_comm p k,← mul_assoc,Nat.cast_mul]
      exact ⟨X,Y,A,B,(hX.down dm).trans hx,(hY.down dm).trans hy,S,T⟩
  obtain ⟨j,hj⟩ := d
  rw [hj] at hL ⊢
  have hd : (M:ℤ) ∣ (↑(M*j):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right M j)
  obtain ⟨x,y,a,b,hx,hy,s,k⟩ := f j (Nat.pos_of_mul_pos_left hL)
  exact ⟨x,y,a,b,s,k,chart_transfer hx hy Paper.prefix_basis (k.down hd)⟩

/-- For any reduced center and any sieve prefix we have a lift of
the genuine parameter law with the seven-coordinate l² estimate.
The noises may be any fixed vectors, in particular multiples of M. -/
theorem lifted_seven {L i : ℕ} (r : Center) (hL : 0 < L) (d : M ∣ L)
    (hq : r.val.den ∣ L) (hi : i < 16) :
    ∃ x y a b, (∀ z, Cong M (Prefix.chart x y a b z) (Paper.prefixChart z)) ∧
      ∀ (o s t : Param) (n p : Vector9) (f : Param → ℂ),
      (reduced r (J^i):ℝ)^7 * (∑ z ∈ params s (L/(J^i)), ‖∑ z' ∈ params t (L/(J^i)),
        f z' * shiftedWave r x y a b (J^i) o n p z z'‖^2) ≤
      ((L/(J^i):ℕ):ℝ)^14 * ∑ z ∈ params t (L/(J^i)), ‖f z‖^2 := by
  obtain ⟨x,y,a,b,h,k,eq⟩ := lift_chart hL d
  have dv : J^i ∣ M := (Paper.scale_dvd_half hi.le).trans ⟨2,by
    rw [mul_comm,Paper.prefix_double]⟩
  exact ⟨x,y,a,b,eq,fun o s t n p f => seven_l2 r h.split k hq (dv.trans d) o s t n p f hL⟩

end FiniteBorsuk.HeightArc
