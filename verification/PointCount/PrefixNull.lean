import PointCount.PrefixBezout

/-!
A correction map along a null direction for the kernel of Section 7.
All vectors are in the original nine coordinates. The choice of a
linear combination depends only on its two scalar products modulo m.
Thus the direction can be recovered from the output even when the
output is subsequently reduced modulo m.
-/
set_option autoImplicit false
namespace PointCount.Prefix
open Configuration
variable {m : Nat} {x y u v P V : Vector9}

theorem Orth.plus (hx : Orth m u v x) (hy : Orth m u v y) (t : Int) :
    Orth m u v (Prefix.plus x t y) := by
  rw [Orth,dot_plus,dot_plus]
  exact ⟨Int.dvd_add hx.1 (Int.dvd_mul_of_dvd_right hy.1),
    Int.dvd_add hx.2 (Int.dvd_mul_of_dvd_right hy.2)⟩

structure NullPair (m : Nat) (u v P V : Vector9) : Prop where
  first : Orth m u v P
  second : Orth m u v V
  normP : (m : Int) ∣ dot P P
  cross : (m : Int) ∣ dot P V
  normV : (m : Int) ∣ dot V V

namespace NullPair
def Ready (m : Nat) (P V x : Vector9) : Prop :=
  (2 : Int) ∣ dot x x ∧ ∃ a b : Int, (m : Int) ∣ a*dot x P + b*dot x V - 1

def Hit (m : Nat) (x : Vector9) : Prop := (m : Int) ∣ 2 * dot x x

theorem Hit.congr (h : Cong m x y) : Hit m x ↔ Hit m y := by
  have step (a b : Vector9) (g : Cong m a b) (k : Hit m b) : Hit m a := by
    have e := Int.dvd_add (Int.dvd_mul_of_dvd_right (b := 2) g.sq) k
    rwa [show 2*(dot a a-dot b b)+2*dot b b=2*dot a a by grind] at e
  exact ⟨step _ _ h.symm,step _ _ h⟩

private noncomputable def coeff (m : Nat) (a b : Int) : Int × Int :=
  Classical.epsilon (fun k : Int × Int => (m : Int) ∣ k.1*a + k.2*b - 1)

private def combine (P V : Vector9) (k : Int × Int) : Vector9 :=
  fun i => k.1 * P i + k.2 * V i

private theorem combine_dot (P V x : Vector9) (k : Int × Int) :
    dot (combine P V k) x = k.1 * dot P x + k.2 * dot V x := by
  unfold dot combine
  induction List.finRange 9 with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

noncomputable def pivot (m : Nat) (P V x : Vector9) : Vector9 :=
  combine P V (coeff m (dot x P % m) (dot x V % m))

private theorem annihilate {t : Vector9} (a : (m : Int) ∣ dot P t)
    (b : (m : Int) ∣ dot V t) (x : Vector9) : (m : Int) ∣ dot (pivot m P V x) t := by
  rw [pivot,combine_dot]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_right a) (Int.dvd_mul_of_dvd_right b)

theorem pivot_orth (h : NullPair m u v P V) (x : Vector9) :
    Orth m u v (pivot m P V x) :=
  ⟨annihilate h.first.1 h.second.1 x,annihilate h.first.2 h.second.2 x⟩

theorem pivot_null (h : NullPair m u v P V) (x : Vector9) :
    (m : Int) ∣ dot (pivot m P V x) (pivot m P V x) := by
  apply annihilate
  · rw [dot_sym]
    exact annihilate h.normP (by rw [dot_sym]; exact h.cross) x
  · rw [dot_sym]
    exact annihilate h.cross h.normV x

private theorem reduce (m : Nat) (p q a b : Int) :
    ((m : Int) ∣ a * (p % m) + b * (q % m) - 1) ↔
    ((m : Int) ∣ a * p + b * q - 1) := by
  have e := Int.emod_add_mul_ediv p m
  have f := Int.emod_add_mul_ediv q m
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+a*(p/m)+b*(q/m),by grind⟩
  · rintro ⟨k,hk⟩
    exact ⟨k-a*(p/m)-b*(q/m),by grind⟩

theorem Ready.unit (h : Ready m P V x) : (m : Int) ∣ dot x (pivot m P V x) - 1 := by
  rw [dot_sym,pivot,combine_dot,dot_sym P x,dot_sym V x]
  apply (reduce _ _ _ _ _).mp
  apply Classical.epsilon_spec (p := fun k : Int × Int =>
    (m : Int) ∣ k.1*(dot x P % m) + k.2*(dot x V % m) - 1)
  obtain ⟨a,b,e⟩ := h.2
  exact ⟨(a,b),(reduce _ _ _ a b).mpr e⟩

def tag (m : Nat) (x : Vector9) : Int := (dot x x / 2) % ((m/4 : Nat):Int)
noncomputable def correct (m : Nat) (P V x : Vector9) : Vector9 :=
  plus x (-(tag m x)) (pivot m P V x)

theorem tag_range (hm : 0 < m) (d : 4 ∣ m) (x : Vector9) :
    (tag m x).toNat ∈ List.range (m/4) ∧ ((tag m x).toNat : Int) = tag m x := by
  have eq := Nat.mul_div_cancel' d
  have lo := Int.emod_nonneg (dot x x / 2) (show ((m/4:Nat):Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (dot x x / 2) (show (0:Int) < (↑(m/4:Nat):Int) by omega)
  rw [List.mem_range,tag]
  omega

theorem correct_hit (h : NullPair m u v P V) (d : 4 ∣ m) (hx : Ready m P V x) :
    Hit m (correct m P V x) := by
  let a := (dot x x / 2) / ((m/4:Nat):Int)
  have tag_eq : 2*dot x x - 4*tag m x = (m:Int)*a := by
    have e : (m : Int) = 4 * (↑(m/4:Nat):Int) := by
      have eq := Nat.mul_div_cancel' d
      omega
    have f : tag m x + (↑(m/4:Nat):Int)*a = dot x x / 2 := Int.emod_add_mul_ediv _ _
    have even := hx.1
    have norm : 2*(dot x x/2) = dot x x := by omega
    grind
  obtain ⟨b,hb⟩ := hx.unit
  obtain ⟨c,hc⟩ := h.pivot_null x
  rw [Hit,correct,sq_plus]
  exact ⟨a - 4*tag m x*b + 2*(tag m x)^2*c,by grind⟩

theorem correct_orth (h : NullPair m u v P V) (hx : Orth m u v x) :
    Orth m u v (correct m P V x) := hx.plus (h.pivot_orth _) _

private theorem unchanged (h : NullPair m u v P V) (x : Vector9) :
    pivot m P V (correct m P V x) = pivot m P V x := by
  have e (t : Vector9) (dv : (m : Int) ∣ dot (pivot m P V x) t) :
      dot (correct m P V x) t % m = dot x t % m := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [correct,dot_plus]
    obtain ⟨a,ha⟩ := dv
    exact Int.emod_eq_zero_of_dvd ⟨-tag m x*a,by grind⟩
  unfold pivot
  rw [e P (annihilate h.normP (by rw [dot_sym]; exact h.cross) x),
      e V (annihilate h.cross h.normV x)]

theorem retrieve (h : NullPair m u v P V)
    (same : Cong m (correct m P V x) (correct m P V y)) (tags : tag m x = tag m y) :
    Cong m x y := by
  have p : pivot m P V x = pivot m P V y := by
    rw [← h.unchanged x,← h.unchanged y]
    unfold pivot
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (same.left P)),
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (same.left V))]
  intro i
  have e := same i
  unfold correct plus at e
  rwa [p,tags,show x i + -tag m y * pivot m P V y i -
    (y i + -tag m y * pivot m P V y i) = x i - y i by omega] at e

end NullPair
end PointCount.Prefix
