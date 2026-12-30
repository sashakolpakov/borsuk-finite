import FiniteBorsuk.HeightRecipe
import FiniteBorsuk.HeightExactPrimes

/-!
# Uniqueness of the CRT recipe at the manuscript modulus

A pair of natural vectors is a solution when all entries are below M,
the odd-prime pairs follow the least admissible digit rule, and the
dyadic pair comes from the specified quadratic. These conditions
characterize the literal integer vectors used to define the sieve.
-/

namespace FiniteBorsuk.HeightRecipe
open PointCount.SieveData HeightArc

private theorem compare {a b x y : ℕ} (l : a < x ∨ (a = x ∧ b ≤ y))
    (r : x < a ∨ (x = a ∧ y ≤ b)) : a = x ∧ b = y := by omega

theorem digits_unique {n p A B X Y : ℕ} (hn : 0 < n) (u : Digits p n A B)
    (v : Digits p n X Y) : A ≡ X [MOD p^n] ∧ B ≡ Y [MOD p^n] := by
  have go (k : ℕ) (hk : k+1 ≤ n) : A ≡ X [MOD p^(k+1)] ∧ B ≡ Y [MOD p^(k+1)] := by
    induction k with
    | zero =>
      rw [zero_add,pow_one]
      exact compare (u.1.2 _ _ v.1.1) (v.1.2 _ _ u.1.1)
    | succ k ih =>
      have h := ih (by omega)
      have a := u.2 (k+1) (by omega) hk
      have b := v.2 (k+1) (by omega) hk
      have lift {l r : ℕ} (e : l ≡ r [MOD p^(k+1)]) :
          l % p^(k+1+1) ≡ r % p^(k+1+1) [MOD p^(k+1)] := by
        have div : p^(k+1) ∣ p^(k+1+1) := pow_dvd_pow _ (by omega)
        exact ((Nat.mod_modEq _ _).of_dvd div).trans
          (e.trans ((Nat.mod_modEq _ _).of_dvd div).symm)
      exact compare (a.2 _ _ b.1 (lift h.1).symm (lift h.2).symm)
        (b.2 _ _ a.1 (lift h.1) (lift h.2))
  cases n with
  | zero => omega
  | succ k => exact go k le_rfl

theorem odd_unique {p : ℕ} (hp : p ∈ smallPrimes) (ho : 2 < p)
    {A B X Y : Vec} (a : OddRecipe p A B) (b : OddRecipe p X Y) (i : Fin 9) :
    A i ≡ X i [MOD modulusAt p] ∧ B i ≡ Y i [MOD modulusAt p] := by
  have first := digits_unique (precision_pos hp) a.1 b.1
  have e : A i ≡ X i [MOD modulusAt p] := by
    by_cases h : 2 ≤ i.val
    · exact ((a.2 i).1 h).trans ((b.2 i).1 h).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact first.1
    · exact first.2
  have p' := ((mem_smallPrimes p).mp hp).1
  have c : Nat.Coprime p 2 :=
    p'.coprime_iff_not_dvd.mpr (fun d => ho.not_ge (Nat.le_of_dvd (by decide) d))
  exact ⟨e, Nat.ModEq.cancel_left_of_coprime (c.pow_left (precision p))
    (e.add_right_cancel (((a.2 i).2).trans (b.2 i).2.symm))⟩

theorem two_unique {A B X Y : Vec} (a : TwoRecipe A B) (b : TwoRecipe X Y) (i : Fin 9) :
    A i ≡ X i [MOD modulusAt 2] ∧ B i ≡ Y i [MOD modulusAt 2] := by
  obtain ⟨s,hs,u,a⟩ := a
  obtain ⟨t,ht,v,b⟩ := b
  have eq : s = t := (Nat.mod_eq_of_lt hs).symm.trans
    ((show s % modulusAt 2 = t % modulusAt 2 from root_unique u v).trans (Nat.mod_eq_of_lt ht))
  subst t
  have e := (a i).1.trans (b i).1.symm
  exact ⟨e, Nat.ModEq.cancel_left_of_coprime (dyadic_unit s (precision 2))
    (e.add_right_cancel ((a i).2.trans (b i).2.symm))⟩

private theorem modulus_aux (m j : ℕ) (s : Finset ℕ)
    (h : m = j^32) (e : j = ∏ p ∈ s, p^(Nat.log p (10^11))) :
    m = ∏ p ∈ s, modulusAt p := by
  rw [h,e,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p _ => by
    rw [modulusAt,precision,← pow_mul,mul_comm]

theorem modulus_product : M = ∏ p ∈ smallPrimes, modulusAt p :=
  modulus_aux _ _ _ modulus prime_product.2

private theorem combine_aux {x y m : ℕ} (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (prod : m = ∏ p ∈ P, modulusAt p) (eq : ∀ p ∈ P, x ≡ y [MOD modulusAt p]) :
    x ≡ y [MOD m] := by
  have go (s : Finset ℕ) (hs : s ⊆ P) : x ≡ y [MOD ∏ p ∈ s, modulusAt p] := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact Nat.modEq_one
    | @insert p s h ih =>
      rw [Finset.prod_insert h]
      have sub : s ⊆ P := (Finset.subset_insert _ _).trans hs
      have inP := hs (Finset.mem_insert_self _ _)
      have co : (modulusAt p).Coprime (∏ q ∈ s, modulusAt q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have a := hp p inP
        have b := hp q (sub hq)
        have d : Nat.Coprime p q :=
          a.coprime_iff_not_dvd.mpr (fun k => h (((Nat.prime_dvd_prime_iff_eq a b).mp k).symm ▸ hq))
        exact (d.pow_left _).pow_right _
      exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨eq _ inP,ih sub⟩
  rw [prod]
  exact go _ (Finset.Subset.refl _)

private theorem combine {x y : ℕ} (eq : ∀ p ∈ smallPrimes, x ≡ y [MOD modulusAt p]) :
    x ≡ y [MOD M] :=
  combine_aux smallPrimes (fun p hp => ((mem_smallPrimes p).mp hp).1) modulus_product eq

def Recipe (X Y : Vec) : Prop :=
  (∀ i, X i < M ∧ Y i < M) ∧ TwoRecipe X Y ∧
    ∀ p : ℕ, p.Prime → 2 < p → p ≤ 3000 → OddRecipe p X Y

theorem verified_recipe : Recipe U V :=
  ⟨fun i => (canonical i).2.2,two_recipe,fun _ hp ho hu => odd_recipe hp ho hu⟩

theorem recipe_unique {A B X Y : Vec} (a : Recipe A B) (b : Recipe X Y) :
    A = X ∧ B = Y := by
  have e (i : Fin 9) (p : ℕ) (hp : p ∈ smallPrimes) :
      A i ≡ X i [MOD modulusAt p] ∧ B i ≡ Y i [MOD modulusAt p] := by
    obtain ⟨h,hu⟩ := (mem_smallPrimes p).mp hp
    rcases h.two_le.eq_or_lt with rfl | l
    · exact two_unique a.2.1 b.2.1 i
    exact odd_unique hp l (a.2.2 _ h l hu) (b.2.2 _ h l hu) i
  have lift {x y : ℕ} (hx : x < M) (hy : y < M) (h : ∀ p ∈ smallPrimes, x ≡ y [MOD modulusAt p]) :
      x = y :=
    (Nat.mod_eq_of_lt hx).symm.trans ((show x%M = y%M from combine h).trans (Nat.mod_eq_of_lt hy))
  exact ⟨funext fun i => lift (a.1 i).1 (b.1 i).1 (fun p hp => (e i p hp).1),
    funext fun i => lift (a.1 i).2 (b.1 i).2 (fun p hp => (e i p hp).2)⟩

/-- The two signed vectors used by Paper.A are precisely the natural
residues selected by the recipe, embedded in the integers. -/
theorem recipe_iff (X Y : Vec) : Recipe X Y ↔
    (∀ i, u i = (X i:ℤ)) ∧ (∀ i, v i = (Y i:ℤ)) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := recipe_unique verified_recipe h
    exact ⟨fun i => (canonical i).1,fun i => (canonical i).2.1⟩
  rintro ⟨x,y⟩
  have a : X = U := funext fun i => Int.natCast_inj.mp ((x i).symm.trans (canonical i).1)
  have b : Y = V := funext fun i => Int.natCast_inj.mp ((y i).symm.trans (canonical i).2.1)
  rw [a,b]
  exact verified_recipe

end FiniteBorsuk.HeightRecipe
