import FiniteBorsuk.HeightOrders
import FiniteBorsuk.HeightGroupCover
import FiniteBorsuk.HeightArcPowers
import PointCount.PrefixTotals

/-! Classify the remaining reduced orders and the smallest
possible coprime part in the grouped terms. -/
noncomputable section
open PointCount SieveData
open scoped Classical
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc

private theorem order_factor {n d p : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hp : p.Prime) (he : p ∣ d / d.gcd n) :
    p ^ (n.factorization p + 1) ∣ d := by
  have pos := Nat.div_pos (Nat.gcd_le_left n hd) (Nat.gcd_pos_of_pos_left n hd)
  have h := hp.factorization_pos_of_dvd pos.ne' he
  rw [Nat.factorization_div (Nat.gcd_dvd_left d n),Nat.factorization_gcd hd.ne' hn.ne'] at h
  change 0 < d.factorization p - min (d.factorization p) (n.factorization p) at h
  exact (hp.pow_dvd_iff_le_factorization hd.ne').mpr (by omega)

theorem outside_large {e : ℕ} (h : e ∈ (goodParts M).erase 1) :
    3000 < e ∧ Odd e := by
  obtain ⟨hne,he⟩ := Finset.mem_erase.mp h
  obtain ⟨_,_,cop⟩ := goodParts_mem.mp he
  have copJ := cop.coprime_dvd_right (show J ∣ M from
    modulus.symm ▸ dvd_pow_self _ (by decide : 32 ≠ 0))
  have no (p : ℕ) (hp : p.Prime) (d : p ∣ e) : 3000 < p := by
    by_contra! le
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,d,(prime_dvd_J hp).mpr le⟩) copJ
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd hne
  exact ⟨(no p hp d).trans_le (Nat.le_of_dvd (goodParts_mem.mp he).1 d),
    Nat.odd_iff.mpr (by
      have k : ¬2 ∣ e := fun h => (by decide : ¬3000 < 2) (no 2 Nat.prime_two h)
      omega)⟩

private theorem member_of_good_part {R e m : ℕ} {r : Center} (hR : 0 < R)
    (he : e ∈ goodParts m) (hd : orderR R r ∣ J*e) (de : e ∣ orderR R r) :
    r ∈ groupedCenters (R^2*J) m := by
  rw [groupedCenters,Finset.mem_biUnion]
  refine ⟨e,he,?_⟩
  rw [outside,Finset.mem_filter]
  constructor
  · rw [mem_centers (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hR) Paper.J_pos)
      (goodParts_mem.mp he).1),Nat.mul_assoc,← orderR_dvd]
    exact hd
  exact de.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))

private theorem remaining_aux {T R m : ℕ} (hm : m = J^32) (hR : 0 < R) {r : Center}
    (h : r ∈ leftover T (R^2*J) m) :
    m < orderR R r ∨ ∃ p ∈ smallPrimes, jumpPower p ∣ orderR R r := by
  let d := orderR R r
  have hp : 0 < d := orderR_pos R r
  by_cases big : m < d
  · exact Or.inl big
  let e := d / d.gcd J
  have ep : 0 < e := Nat.div_pos (Nat.gcd_le_left J hp) (Nat.gcd_pos_of_pos_left _ hp)
  have de : e ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have nope : ¬e.Coprime J := by
    intro cop
    have hM : e.Coprime m := by rw [hm]; exact cop.pow_right 32
    have he : e ∈ goodParts m :=
      goodParts_mem.mpr ⟨ep,(Nat.le_of_dvd hp de).trans (not_lt.mp big),hM⟩
    have dJ : d ∣ J*e := (partial_dvd hp).mp (dvd_refl e)
    rw [leftover,Finset.mem_sdiff] at h
    exact h.2 (member_of_good_part (r := r) (m := m) (e := e) hR he dJ de)
  obtain ⟨p,hp',pe,pJ⟩ := Nat.Prime.not_coprime_iff_dvd.mp nope
  exact Or.inr ⟨p,(mem_smallPrimes p).mpr ⟨hp',(prime_dvd_J hp').mp pJ⟩,
    order_factor Paper.J_pos hp hp' pe⟩

theorem remaining_order {T R : ℕ} (hR : 0 < R) {r : Center}
    (h : r ∈ leftover T (R^2*J) M) :
    M < orderR R r ∨ ∃ p ∈ smallPrimes, jumpPower p ∣ orderR R r :=
  remaining_aux modulus hR h

end FiniteBorsuk.HeightArc
