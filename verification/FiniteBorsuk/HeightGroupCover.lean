import FiniteBorsuk.HeightArcScaled
import FiniteBorsuk.HeightArcGroup

/-! Simultaneous partition of all kept rational centers. A center in
group e has grid modulus exactly Me, which proves disjointness. -/
noncomputable section
open scoped Classical
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc

def goodParts (m : ℕ) := (Finset.Icc 1 m).filter (fun e => e.Coprime m)

def groupedCenters (b m : ℕ) := (goodParts m).biUnion (outside b)

def leftover (T b m : ℕ) := upTo T \ groupedCenters b m

variable {b e m T : ℕ}

theorem goodParts_mem : e ∈ goodParts m ↔ 0 < e ∧ e ≤ m ∧ e.Coprime m := by
  simp only [goodParts,Finset.mem_filter,Finset.mem_Icc,and_assoc]
  rfl

theorem outside_one (b : ℕ) : outside b 1 = centers b := by
  simp [outside]

theorem group_modulus (hb : b ∣ m) (he : e ∈ goodParts m) {r : Center}
    (hr : r ∈ outside b e) : Nat.lcm m r.val.den = m*e := by
  obtain ⟨he,hm,cop⟩ := goodParts_mem.mp he
  have mp := he.trans_le hm
  have bp := Nat.pos_of_dvd_of_pos hb mp
  obtain ⟨q,hq,eq⟩ := (mem_outside bp he r).mp hr
  rw [eq]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (dvd_mul_right _ _) (by
      rw [Nat.mul_comm e q]
      exact Nat.mul_dvd_mul (hq.trans hb) (dvd_refl e))
  exact cop.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
    ((dvd_mul_right e q).trans (Nat.dvd_lcm_right _ _))

theorem group_disjoint (hb : b ∣ m) :
    Set.PairwiseDisjoint (↑(goodParts m) : Set ℕ) (outside b) := by
  intro e he f hf neq
  apply Finset.disjoint_left.mpr
  intro r h g
  have mp := (goodParts_mem.mp he).1.trans_le (goodParts_mem.mp he).2.1
  exact neq (Nat.eq_of_mul_eq_mul_left mp
    ((group_modulus hb he h).symm.trans (group_modulus hb hf g)))

theorem group_sub (hb : b ∣ m) (ht : m^2 ≤ T) : groupedCenters b m ⊆ upTo T := by
  intro r hr
  obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hr
  have eq := group_modulus hb he h
  rw [mem_upTo]
  have dm : r.val.den ∣ m*e := eq ▸ Nat.dvd_lcm_right m r.val.den
  obtain ⟨ep,em,_⟩ := goodParts_mem.mp he
  exact (Nat.le_of_dvd (Nat.mul_pos (ep.trans_le em) ep) dm).trans
    ((Nat.mul_le_mul_left m em).trans (by rwa [sq] at ht))

theorem group_sum {E : Type*} [AddCommMonoid E] (F : ℕ → Center → E) (hm : 0 < m)
    (hb : b ∣ m) (ht : m^2 ≤ T) :
    (∑ r ∈ upTo T, F (Nat.lcm m r.val.den) r) =
      (∑ r ∈ centers b, F m r) +
      (∑ e ∈ (goodParts m).erase 1, ∑ r ∈ outside b e, F (m*e) r) +
      ∑ r ∈ leftover T b m, F (Nat.lcm m r.val.den) r := by
  have one : 1 ∈ goodParts m := goodParts_mem.mpr ⟨by decide, hm, Nat.coprime_one_left _⟩
  have eq := Finset.sum_sdiff (f := fun r => F (Nat.lcm m r.val.den) r) (group_sub hb ht)
  rw [add_comm] at eq
  refine eq.symm.trans (congrArg (· + ∑ r ∈ leftover T b m, F (Nat.lcm m r.val.den) r) ?_)
  rw [groupedCenters,Finset.sum_biUnion (group_disjoint hb)]
  have g : (∑ e ∈ goodParts m, ∑ r ∈ outside b e, F (Nat.lcm m r.val.den) r) =
      ∑ e ∈ goodParts m, ∑ r ∈ outside b e, F (m*e) r := by
    exact Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun r hr =>
      congrArg (fun n => F n r) (group_modulus hb he hr)
  rw [g,← Finset.add_sum_erase _ _ one,outside_one,Nat.mul_one]

end FiniteBorsuk.HeightArc
