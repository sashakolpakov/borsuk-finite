import FiniteBorsuk.HeightLeast
import FiniteBorsuk.HeightArcPowers

/-!
# Kernel checks for the local sieve recipes

Only two coordinates need separate reductions at each odd prime. Check
the constant coordinates and the relation defining the second vector
once at the full odd part. At two we include the top two bits of the
root of 1+s+2s², even though they disappear in 1+4s.
-/

namespace FiniteBorsuk.HeightRecipe
open PointCount.SieveData HeightArc

def precision (p : ℕ) := 32 * Nat.log p (10^11)
def modulusAt (p : ℕ) := p^(precision p)

def U (i : Fin 9) := (u i).toNat
def V (i : Fin 9) := (v i).toNat

def oddTest (p A B : ℕ) : Bool :=
  let q := modulusAt p
  let a := A%q
  let b := B%q
  decide (a < p ∧ 0 < b%p ∧ 2*(b%p) < p ∧ (1+a^2+b^2) % q = 0) &&
    (List.range a).all (excluded p)

private def testRange (A B : ℕ) : ℕ → ℕ → Bool
  | 0, a => if sieveCandidate a && decide (2 < a) then oddTest a A B else true
  | d+1, a => testRange A B d a && testRange A B d (a + 2^d)

private theorem testRange_spec {A B p : ℕ} (hp : sieveCandidate p = true) (ho : 2 < p)
    (d a : ℕ) (hl : a ≤ p) (hu : p < a + 2^d) (h : testRange A B d a = true) :
    oddTest p A B = true := by
  induction d generalizing a with
  | zero =>
    have e : a = p := by rw [Nat.pow_zero] at hu; omega
    simpa only [testRange,e,hp,decide_eq_true ho,Bool.and_self,ite_true] using h
  | succ d ih =>
    rw [testRange,Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hu
    by_cases lt : p < a + 2^d
    · exact ih a hl lt h.1
    · exact ih _ (Nat.le_of_not_lt lt) (by omega) h.2

set_option maxHeartbeats 18000000 in
private theorem verified : testRange (U 0) (U 1) 12 1 = true := by decide +kernel

theorem odd_checked {p : ℕ} (h : p ∈ smallPrimes) (ho : 2 < p) :
    oddTest p (U 0) (U 1) = true := by
  obtain ⟨hp,hi⟩ := (mem_smallPrimes p).mp h
  have cand : sieveCandidate p = true := by
    rw [sieveCandidate,decide_eq_true_eq]
    exact ⟨hp.two_le,hi,hp.coprime_factorial_of_lt
      (lt_of_le_of_lt (min_le_left _ _) (by omega))⟩
  exact testRange_spec cand ho 12 1 hp.pos (hi.trans_lt (by decide)) verified

theorem canonical : ∀ i : Fin 9, u i = (U i : ℤ) ∧ v i = (V i : ℤ) ∧ U i < M ∧ V i < M :=
  by decide +kernel

def oddPart := M / modulusAt 2

theorem even_divides : modulusAt 2 ∣ M := by decide +kernel

theorem fixed_odd : ∀ i : Fin 9,
    (2 ≤ i.val → U i ≡ (if i = 2 then 1 else 0) [MOD oddPart]) ∧
    2 * V i + U i ≡ (if i = 2 then 2 else 0) [MOD oddPart] := by decide +kernel

def root : ℕ :=
  0x5cc69a27bbe0b2868363f757aaf5a95419829f994cf003f04c39cfe9d112d53dab7775a753e848084704d7aaa555511b659bd2885de11fe32e1b74014373bac67d34b963a160cc0986b85b35ee879e405002bb96c6c8b3387e7c07b9323900dbbd52060545683123c680c7350ea9d77e6423ab9e466aa1c82cab56885228c7b73a8e7c6fdcf0148e866d2ed8e726302d

def dyadicHead (s : ℕ) (i : Fin 9) : ℕ :=
  if i = 0 then 1+4*s else if i.val ≤ 3 then 1 else if i = 4 then 2 else 0

def dyadicC (s : ℕ) := 1+4*s+2
def dyadicW (i : Fin 9) : ℕ := if i = 0 ∨ i = 4 then 1 else 0

theorem dyadic_checked :
    root < modulusAt 2 ∧ 1 + root + 2*root^2 ≡ 0 [MOD modulusAt 2] ∧
    ∀ i, U i ≡ dyadicHead root i [MOD modulusAt 2] ∧
      (dyadicC root)^2 * V i + U i ≡ dyadicC root * dyadicW i [MOD modulusAt 2] :=
  by decide +kernel

end FiniteBorsuk.HeightRecipe
