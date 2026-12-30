import PointCount.PrefixTotals

/-!
Two prescribed parities and a common-divisor condition modulo an even
number. The loss is bounded by summing over *all* divisors d ≥ 3. For
each d that can occur, the parity conditions and divisibilities specify
one class modulo 2d. This gives a lower bound of one eighth of the box
without factoring its side length.
-/

set_option autoImplicit false
namespace PointCount.Prefix
namespace Pairs

abbrev Pair := Vec 2
def parity (e : Int) : Pair := fun i => if i = 0 then 1 else e

def Primitive (m : Nat) (x : Pair) : Prop :=
  ∀ d : Nat, 0 < d → d ∣ m → ((d : Int) ∣ x 0) → ((d : Int) ∣ x 1) → d = 1

noncomputable def good (o : Pair) (m : Nat) (e : Int) :=
  select (box o m) (fun x => Cong 2 x (parity e) ∧ Primitive m x)

theorem mem_good {o x : Pair} {m : Nat} {e : Int} :
    x ∈ good o m e ↔ Inside o m x ∧ Cong 2 x (parity e) ∧ Primitive m x := by
  rw [good,mem_select,mem_box]

theorem nodup (o : Pair) (m : Nat) (e : Int) : (good o m e).Nodup :=
  select_nodup (box_nodup _ _) _

theorem odd_of_dvd {x : Int} {d : Nat} (odd : 2 ∣ x-1) (dx : (d : Int) ∣ x) :
    (2 : Int) ∣ (d : Int)-1 := by
  by_cases h : 2 ∣ (d : Int)
  · have := Int.dvd_trans h dx
    omega
  · omega

theorem odd_cancel_two {a b : Int} (odd : 2 ∣ a-1) (h : 2 ∣ a*b) : 2 ∣ b := by
  have g : 2 ∣ (a-1)*b := Int.dvd_mul_of_dvd_left odd
  have r := Int.dvd_sub h g
  rwa [show a*b-(a-1)*b=b by grind] at r

private theorem doubled {m d : Nat} (even : 2 ∣ m) (dm : d ∣ m)
    (odd : 2 ∣ (d : Int)-1) : 2*d ∣ m := by
  obtain ⟨k,rfl⟩ := dm
  have e := Int.natCast_dvd_natCast.mpr even
  rw [Int.natCast_mul] at e
  have dk := Int.natCast_dvd_natCast.mp (show ((2:Nat):Int) ∣ (k:Int) from odd_cancel_two odd e)
  rw [Nat.mul_comm d k]
  exact Nat.mul_dvd_mul_right dk d

private def scaled (d : Nat) (e : Int) : Pair := fun i => (d : Int)*parity e i

private theorem class_of_dvd {d : Nat} {x : Pair} {e : Int}
    (h : Cong 2 x (parity e)) (dx : (d : Int) ∣ x 0) (dy : (d : Int) ∣ x 1) :
    Cong ((↑(2*d) : Int)) x (scaled d e) := by
  have odd := odd_of_dvd (show 2 ∣ x 0 - 1 from h 0) dx
  intro i
  have dv : (d : Int) ∣ x i := by
    rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
    · exact dx
    · exact dy
  obtain ⟨a,ha⟩ := dv
  have sub := Int.dvd_sub (h i) (Int.dvd_mul_of_dvd_left (c := parity e i) odd)
  rw [show x i - parity e i - ((d : Int)-1)*parity e i = (d : Int)*(a-parity e i) by grind] at sub
  obtain ⟨b,hb⟩ := odd_cancel_two odd sub
  rw [Int.natCast_mul]
  change 2*(d : Int) ∣ x i - (d : Int) * parity e i
  exact ⟨b, by grind⟩

private noncomputable def badClass (o : Pair) (m : Nat) (e : Int) (d : Nat) :=
  if 2*d ∣ m then select (box o m) (fun x => Cong (↑(2*d) : Int) x (scaled d e)) else []

private noncomputable def bad (o : Pair) (m : Nat) (e : Int) : Nat → List Pair
  | 0 => []
  | n+1 => bad o m e n ++ badClass o m e (n+3)

private theorem covered {d n : Nat} (lo : 3 ≤ d) (hi : d ≤ n+2)
    (o : Pair) (m : Nat) (e : Int) :
    badClass o m e d ⊆ bad o m e n := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x hx
    rw [bad,List.mem_append]
    by_cases eq : d = n+3
    · exact .inr (eq ▸ hx)
    · exact .inl (ih (by omega) hx)

private theorem cover {m : Nat} (hm : 0 < m) (even : 2 ∣ m)
    (o : Pair) (e : Int) :
    select (box o m) (fun x => Cong 2 x (parity e)) ⊆ good o m e ++ bad o m e m := by
  intro x hx
  obtain ⟨hbox,p⟩ := mem_select.mp hx
  rw [List.mem_append]
  by_cases h : Primitive m x
  · exact .inl (mem_good.mpr ⟨mem_box.mp hbox,p,h⟩)
  right
  apply Classical.byContradiction
  intro none
  apply h
  intro d hd dm dx dy
  apply Classical.byContradiction
  intro ne
  apply none
  have odd := odd_of_dvd (show 2 ∣ x 0 - 1 from p 0) dx
  have up := Nat.le_of_dvd hm dm
  apply covered (d := d) (by omega) (by omega)
  rw [badClass,ite_eq_left (doubled even dm odd)]
  exact mem_select.mpr ⟨hbox,class_of_dvd p dx dy⟩

private theorem step {m d : Nat} (hm : 0 < m) (hd : 0 < d) (o : Pair) (e : Int) :
    (badClass o m e (d+1)).length + (m/2)^2/(d+1) ≤ (m/2)^2/d := by
  let L := m/2
  let t := L/(d+1)
  have bound : (badClass o m e (d+1)).length ≤ t*t := by
    unfold badClass
    split
    · rename_i dvd
      change count o m _ ≤ t*t
      rw [count_class_dvd (by omega) hm dvd, ← Nat.div_div_eq_div_mul, Nat.pow_succ,Nat.pow_one]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have le : t*t*(d+1) ≤ L^2/(d+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr
    rw [show t*t*(d+1)*(d+1)=t*(d+1)*(t*(d+1)) by ac_rfl,Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.add_mul]
  have a := Nat.le_trans (Nat.mul_le_mul bound (Nat.le_succ d)) le
  have b := Nat.div_mul_le_self (L^2) (d+1)
  rw [Nat.mul_succ] at b
  exact Nat.le_trans (Nat.add_le_add_right a _) ((Nat.add_comm _ _) ▸ b)

private theorem loss {m : Nat} (hm : 0 < m) (o : Pair) (e : Int) (n : Nat) :
    (bad o m e n).length + (m/2)^2/(n+2) ≤ (m/2)^2/2 := by
  induction n with
  | zero => simp [bad]
  | succ n ih =>
    rw [bad,List.length_append,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (step hm (d := n+2) (by omega) o e) _) ih

private theorem twice_le {a b c : Nat} (h : a ≤ b+c) (g : c*2 ≤ a) :
    4*a ≤ 8*b := by omega

theorem lower {m : Nat} (hm : 0 < m) (even : 2 ∣ m) (o : Pair) (e : Int) :
    m^2 ≤ 8 * (good o m e).length := by
  have s := (select_nodup (box_nodup _ _) _).length_le_of_subset (cover hm even o e)
  change count o m (fun x => Cong ((2:Nat):Int) x (parity e)) ≤ _ at s
  rw [count_class_dvd (by decide) hm even,List.length_append] at s
  have r := loss hm o e m
  have id : m^2 = 4*(m/2)^2 := by
    calc
      _ = (2*(m/2))^2 := congrArg (· ^ 2) (Nat.mul_div_cancel' even).symm
      _ = _ := by rw [Nat.mul_pow]
  have le := Nat.div_mul_le_self ((m/2)^2) 2
  rw [id]
  apply twice_le s
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) r)) le

end Pairs
end PointCount.Prefix
