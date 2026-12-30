import PointCount.PrefixPairs

/-!
Elementary two-pivot correction modulo an arbitrary even modulus.
An odd first pivot allows the second one to be multiplied by a CRT
selector which is one away from the dyadic factor.
-/
set_option autoImplicit false
namespace PointCount.Prefix.Pairs
variable {m : Nat} {x : Pair}

private def Lin (m : Nat) (x : Pair) (p : Int) : Prop :=
  ∃ a b : Int, (m : Int) ∣ a*x 0 + b*x 1 - p

private theorem smallest {P : Nat → Prop} (a : Nat) (h : P a) :
    ∃ d, P d ∧ ∀ e, P e → d ≤ e := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases b : ∃ e, e < a ∧ P e
    · obtain ⟨e,lt,he⟩ := b
      exact ih e lt he
    · exact ⟨a,h,fun e he => Nat.le_of_not_gt (fun lt => b ⟨e,lt,he⟩)⟩

private theorem remainder {p q : Int} (a : Lin m x p) (b : Lin m x q) : Lin m x (p % q) := by
  obtain ⟨u,v,k,h⟩ := a
  obtain ⟨s,t,l,g⟩ := b
  have eq := Int.emod_add_mul_ediv p q
  exact ⟨u-s*(p/q),v-t*(p/q),k-l*(p/q),by grind⟩

theorem bezout (hm : 0 < m) (h : Primitive m x) :
    ∃ a b : Int, (m : Int) ∣ a*x 0 + b*x 1 - 1 := by
  have mLin : Lin m x m := ⟨0,0,-1,by grind⟩
  obtain ⟨d,⟨hd,obj⟩,le⟩ :=
    smallest (P := fun d => 0 < d ∧ Lin m x d) m ⟨hm,mLin⟩
  have divides (z : Int) (hz : Lin m x z) : (d : Int) ∣ z := by
    have r := remainder hz obj
    have lo := Int.emod_nonneg z (show (d : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos z (show 0 < (d : Int) by omega)
    apply Int.dvd_of_emod_eq_zero
    by_cases e : z % d = 0
    · exact e
    · have lower := le (z % d).toNat ⟨by omega,by rw [Int.toNat_of_nonneg lo]; exact r⟩
      omega
  have one := h d hd (Int.natCast_dvd_natCast.mp (divides _ mLin))
    (divides _ ⟨1,0,0,by grind⟩) (divides _ ⟨0,1,0,by grind⟩)
  subst d
  exact obj

private theorem cancel {a b : Int} (odd : 2 ∣ a-1) (k : Nat) (h : a ∣ 2^k*b) : a ∣ b := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    rw [Int.pow_succ',Int.mul_assoc] at h
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,hd⟩ := odd_cancel_two odd (show 2 ∣ a*c by rw [←hc]; exact Int.dvd_mul_right _ _)
    rw [hd,show a*(2*d)=2*(a*d) by grind] at hc
    exact ⟨d,by omega⟩

theorem adjusted (hm : 0 < m) (h : Primitive m x) (odd : 2 ∣ x 0 - 1)
    (D : Int) (k : Nat) (selector : (m : Int) ∣ 2^k * (D-1)) :
    ∃ a b : Int, (m : Int) ∣ a*x 0 + b*(D*x 1) - 1 := by
  let y : Pair := fun i => if i = 0 then x 0 else D*x 1
  have hy : Primitive m y := by
    intro d hd dm dx dy
    change (d : Int) ∣ x 0 at dx
    change (d : Int) ∣ D*x 1 at dy
    apply h d hd dm dx
    apply cancel (odd_of_dvd odd dx) k
    have e := Int.dvd_trans (Int.natCast_dvd_natCast.mpr dm) selector
    have g := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2^k) dy)
      (Int.dvd_mul_of_dvd_left (c := x 1) e)
    rwa [show 2^k*(D*x 1)-2^k*(D-1)*x 1=2^k*x 1 by grind] at g
  exact bezout hm hy

end PointCount.Prefix.Pairs
