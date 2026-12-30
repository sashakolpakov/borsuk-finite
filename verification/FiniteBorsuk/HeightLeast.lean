import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! The odd-prime choices in the height sieve. A failed Fermat
test rules out every smaller first coordinate. The smallest second
coordinate is the smaller square root. At higher precision the first
coordinate stays fixed and the root in this residue class is unique. -/
namespace FiniteBorsuk.HeightRecipe

def Sol (p a b : ℕ) := 1 + a^2 + b^2 ≡ 0 [MOD p]

def First (p a b : ℕ) := Sol p a b ∧
  ∀ x y, Sol p x y → a < x ∨ (a = x ∧ b ≤ y)

def Next (p k a b : ℕ) := Sol (p^(k+1)) a b ∧
  ∀ x y, Sol (p^(k+1)) x y → x ≡ a [MOD p^k] → y ≡ b [MOD p^k] →
    a < x ∨ (a = x ∧ b ≤ y)

def excluded (p x : ℕ) :=
  decide (1+x^2 < p ∧ (p-(1+x^2))^((p-1)/2) % p ≠ 1)

variable {p a b x y k : ℕ}

private theorem smaller (hp : p.Prime) (ho : 2 < p) (hx : excluded p x = true)
    (h : Sol p x y) : False := by
  obtain ⟨l,ne⟩ := of_decide_eq_true hx
  have one : 1+x^2+(p-(1+x^2)) ≡ 0 [MOD p] := by
    rw [Nat.add_sub_of_le l.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have e := Nat.ModEq.add_left_cancel' _ (one.trans (show 1+x^2+y^2 ≡ 0 [MOD p] from h).symm)
  have cp : y.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have d' := Nat.modEq_zero_iff_dvd.mp (e.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_pow d (by decide : 2 ≠ 0))))
    have := Nat.le_of_dvd (by omega) d'
    omega
  have even : 2*((p-1)/2) = p-1 := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    omega
  have f := e.pow ((p-1)/2)
  rw [← pow_mul,even] at f
  apply ne
  have hn : (p-(1+x^2))^((p-1)/2) % p = 1 % p :=
    f.trans (Nat.ModEq.pow_card_sub_one_eq_one hp cp)
  exact hn.trans (Nat.mod_eq_of_lt (by omega))

private theorem square_unique (hp : p.Prime) (h : Sol (p^k) a b)
    (h' : Sol (p^k) a y) (hu : ¬p ∣ b+y) : b ≡ y [MOD p^k] := by
  have sq : b^2 ≡ y^2 [MOD p^k] := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.trans h (Nat.ModEq.symm h'))
  have prod : (b+y)*b ≡ (b+y)*y [MOD p^k] := by
    rw [show (b+y)*b = b^2+b*y by ring,show (b+y)*y = y^2+b*y by ring]
    exact sq.add_right _
  exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hu).pow_left k) prod

private theorem least {m x y : ℕ} (lt : x < m) (h : x ≡ y [MOD m]) : x ≤ y := by
  change x % m = y % m at h
  rw [Nat.mod_eq_of_lt lt] at h
  exact h.trans_le (Nat.mod_le _ _)

theorem first_of_test (hp : p.Prime) (ho : 2 < p) (h : Sol p a b) (hb : 0 < b)
    (low : 2*b < p) (test : (List.range a).all (excluded p) = true) : First p a b := by
  refine ⟨h,fun i j hij => ?_⟩
  rcases lt_trichotomy a i with l|rfl|l
  · exact Or.inl l
  · refine Or.inr ⟨rfl,?_⟩
    by_contra lt
    have hu : ¬p ∣ b+j := fun d => by
      have := Nat.le_of_dvd (by omega) d
      omega
    have q : b ≡ j [MOD p] := by
      simpa only [pow_one] using square_unique (k := 1) hp
        (by simpa only [pow_one] using h : Sol (p^1) a b)
        (by simpa only [pow_one] using hij : Sol (p^1) a j) hu
    exact lt (least (by omega) q)
  · exact (smaller hp ho (List.all_eq_true.mp test i (List.mem_range.mpr l)) hij).elim

theorem next_of_test (hp : p.Prime) (hk : 0 < k) (ha : a < p)
    (hb : b < p^(k+1)) (h : Sol (p^(k+1)) a b)
    (h0 : 0 < b%p) (small : 2*(b%p) < p) : Next p k a b := by
  refine ⟨h, fun x y hxy hx hy => ?_⟩
  have hl : a ≤ x := least (ha.trans_le (Nat.le_self_pow hk.ne' p)) hx.symm
  rcases hl.eq_or_lt with rfl | lt
  · have eq : y % p = b % p := hy.of_dvd (dvd_pow_self p hk.ne')
    have hu : ¬p ∣ b+y := by
      intro d
      have z := Nat.mod_eq_zero_of_dvd d
      rw [Nat.add_mod,eq,Nat.mod_eq_of_lt (by omega : b%p + b%p < p)] at z
      omega
    exact Or.inr ⟨rfl,least hb (square_unique hp h hxy hu)⟩
  · exact Or.inl lt

end FiniteBorsuk.HeightRecipe
