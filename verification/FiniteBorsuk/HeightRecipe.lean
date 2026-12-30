import FiniteBorsuk.HeightRecipeCheck

/-!
# The manuscript's least-digit rule for the literal sieve vectors

The residue of each of the first two coordinates at precision k gives
the first admissible lift of their residues at precision k-1. At two
we identify the unique root of 1+s+2s² at the full precision. All
equations for the companion vector are cleared of unit denominators.
-/

namespace FiniteBorsuk.HeightRecipe
open PointCount.SieveData HeightArc

abbrev Vec := Fin 9 → ℕ

/-- The initial pair is lexicographically least. For subsequent digits
we compare all solutions extending the preceding pair. -/
def Digits (p n A B : ℕ) : Prop :=
  First p (A%p) (B%p) ∧
  ∀ k, 0 < k → k < n → Next p k (A % p^(k+1)) (B % p^(k+1))

def OddRecipe (p : ℕ) (X Y : Vec) : Prop :=
  Digits p (precision p) (X 0) (X 1) ∧
  ∀ i : Fin 9,
    (2 ≤ i.val → X i ≡ (if i = 2 then 1 else 0) [MOD modulusAt p]) ∧
    2 * Y i + X i ≡ (if i = 2 then 2 else 0) [MOD modulusAt p]

def TwoRecipe (X Y : Vec) : Prop :=
  ∃ s < modulusAt 2, 1+s+2*s^2 ≡ 0 [MOD modulusAt 2] ∧
    ∀ i, X i ≡ dyadicHead s i [MOD modulusAt 2] ∧
      (dyadicC s)^2 * Y i + X i ≡ dyadicC s * dyadicW i [MOD modulusAt 2]

theorem precision_pos {p : ℕ} (h : p ∈ smallPrimes) : 0 < precision p := by
  obtain ⟨hp,hu⟩ := (mem_smallPrimes p).mp h
  exact Nat.mul_pos (by decide) (Nat.log_pos hp.one_lt (hu.trans (by decide)))

private theorem test_digits {p A B : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hn : 0 < precision p) (h : oddTest p A B = true) : Digits p (precision p) A B := by
  obtain ⟨ht,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true ht
  have dvd : p ∣ modulusAt p := dvd_pow_self _ hn.ne'
  have ea : A % modulusAt p = A % p :=
    (Nat.mod_eq_of_lt ha).symm.trans (Nat.mod_mod_of_dvd A dvd)
  rw [ea] at ha hl
  rw [Nat.mod_mod_of_dvd B dvd] at hb hc
  have sol (d : ℕ) (hdiv : d ∣ modulusAt p) : Sol d (A%d) (B%d) := by
    have soln : Sol (modulusAt p) (A%modulusAt p) (B%modulusAt p) := hd
    have e := ((Nat.mod_modEq A (modulusAt p)).pow 2).add_left 1
    have e' := e.add ((Nat.mod_modEq B (modulusAt p)).pow 2)
    exact (((Nat.mod_modEq A d).pow 2).add_left 1).add ((Nat.mod_modEq B d).pow 2)
      |>.trans ((e'.symm.trans soln).of_dvd hdiv)
  refine ⟨first_of_test hp ho (sol _ dvd) hb hc hl, ?_⟩
  intro k hk hi
  have div : p^(k+1) ∣ modulusAt p := pow_dvd_pow _ hi
  have low : A % p^(k+1) < p := by
    rw [← Nat.mod_mod_of_dvd A div,ea,Nat.mod_eq_of_lt (ha.trans_le (Nat.le_self_pow
      (Nat.succ_ne_zero k) p))]
    exact ha
  refine next_of_test hp hk low (Nat.mod_lt _ (Nat.pow_pos hp.pos)) (sol _ div) ?_ ?_ <;>
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero k))]

theorem odd_divides {p : ℕ} (h : p ∈ smallPrimes) (ho : 2 < p) :
    modulusAt p ∣ oddPart := by
  have a := log_power_dvd h
  rw [powers_checked] at a
  have b : modulusAt p ∣ M := by
    rw [modulus,modulusAt,precision,mul_comm 32, pow_mul]
    exact pow_dvd_pow_of_dvd a 32
  have hp := ((mem_smallPrimes p).mp h).1
  have co : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (fun d =>
    ho.not_ge (Nat.le_of_dvd (by decide) d))
  have c : Nat.Coprime (modulusAt p) (modulusAt 2) :=
    (co.pow_left _).pow_right _
  apply c.dvd_of_dvd_mul_left
  rwa [oddPart,Nat.mul_div_cancel' even_divides]

theorem odd_recipe {p : ℕ} (hp : p.Prime) (ho : 2 < p) (hu : p ≤ 3000) :
    OddRecipe p U V := by
  have h := (mem_smallPrimes p).mpr ⟨hp,hu⟩
  have d := odd_divides h ho
  exact ⟨test_digits hp ho (precision_pos h) (odd_checked h ho),
    fun i => ⟨fun h' => ((fixed_odd i).1 h').of_dvd d, (fixed_odd i).2.of_dvd d⟩⟩

theorem two_recipe : TwoRecipe U V :=
  ⟨root,dyadic_checked⟩

theorem root_unique {k a b : ℕ} (ha : 1+a+2*a^2 ≡ 0 [MOD 2^k])
    (hb : 1+b+2*b^2 ≡ 0 [MOD 2^k]) : a ≡ b [MOD 2^k] := by
  have co : Nat.Coprime 2 (1+2*(a+b)) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  apply Nat.ModEq.cancel_left_of_coprime (co.pow_left k)
  have eq := (ha.trans hb.symm).add_right (2*a*b)
  rw [show (1+2*(a+b))*a = a+2*a^2+2*a*b by ring,
    show (1+2*(a+b))*b = b+2*b^2+2*a*b by ring]
  rw [add_assoc 1 a,add_assoc 1 b,add_assoc 1,add_assoc 1] at eq
  exact Nat.ModEq.add_left_cancel' 1 eq

theorem dyadic_unit (s k : ℕ) : Nat.Coprime (2^k) ((dyadicC s)^2) :=
  ((Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ dyadicC s by unfold dyadicC; omega)).pow_left _).pow_right _

theorem dyadic_square : (1+4*root)^2+7 ≡ 0 [MOD modulusAt 2] := by
  rw [show (1+4*root)^2+7 = 8*(1+root+2*root^2) by ring]
  simpa only [mul_zero] using dyadic_checked.2.1.mul_left 8

end FiniteBorsuk.HeightRecipe
