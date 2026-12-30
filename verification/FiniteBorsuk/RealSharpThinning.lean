module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Removing nonprimitive vectors from a finite union of residue classes

The short range of common prime divisors uses the spacing Mp inside
each residue class. In the long range we forget the residues and use
spacing p in the whole box. The estimates are finite and uniform in
the choice of the residue classes.
-/

@[expose] public noncomputable section
open scoped Classical

namespace FiniteBorsuk.RealSharp

abbrev IV (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

def content (x : IV n) : ℕ :=
  Finset.univ.gcd fun i => (x i).natAbs

def primitive (s : Finset (IV n)) : Finset (IV n) :=
  s.filter fun x => content x = 1

theorem content_dvd (x : IV n) (i : Fin n) : (content x : ℤ) ∣ x i := by
  rw [Int.ofNat_dvd_left]
  exact Finset.gcd_dvd (Finset.mem_univ i)

theorem content_mul (a : ℤ) (x : IV n) :
    content (fun i => a * x i) = a.natAbs * content x := by
  simp only [content, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq]

/-- Projective separation of primitive points, after fixing a sign. -/
theorem primitive_unique {x y : IV n} (hx : content x = 1) (hy : content y = 1)
    (sign : x ≠ -y) {a b : ℤ} (ha : a ≠ 0) (eq : ∀ i, a * x i = b * y i) : x = y := by
  have he := congrArg content (funext eq)
  rw [content_mul,content_mul,hx,hy,mul_one,mul_one] at he
  rcases Int.natAbs_eq_natAbs_iff.mp he with h | h
  · subst b
    exact funext fun i => mul_left_cancel₀ ha (eq i)
  · exfalso
    apply sign
    funext i
    apply mul_left_cancel₀ ha
    rw [eq, Pi.neg_apply, h, neg_mul, mul_neg, neg_neg]

private theorem spacing {s : Finset (IV n)} {N D : ℕ}
    (hd : 0 < D) (hN : D ≤ N)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ N)
    (sep : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (D : ℤ) ∣ x i - y i) :
    (s.card : ℝ) ≤ (3 * (N : ℝ) / D)^n := by
  let q (x : IV n) (i : Fin n) := (x i + (N : ℤ)) / (D : ℤ)
  let f (x : s) (i : Fin n) : Fin (2*N/D+1) :=
    ⟨(q x.val i).toNat, by
      have hb := bounds x.val x.prop i
      have le := Int.ediv_le_ediv (a := x.val i + (N : ℤ)) (b := (↑(2*N) : ℤ))
        (show 0 < (D : ℤ) by omega) (by omega)
      have eq : (↑(2*N) : ℤ) / D = (↑(2*N / D : ℕ) : ℤ) := by norm_cast
      rw [eq] at le
      exact Nat.lt_succ_of_le (Int.toNat_le.mpr le)⟩
  have hi : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext i
    have hx := bounds x.val x.prop i
    have hy := bounds y.val y.prop i
    have hh := congrArg Fin.val (congrFun eq i)
    change (q x.val i).toNat = (q y.val i).toNat at hh
    have h₁ : 0 ≤ q x.val i := Int.ediv_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ q y.val i := Int.ediv_nonneg (by omega) (by omega)
    have hq : q x.val i = q y.val i := by omega
    have hm : (x.val i + (N : ℤ)) % D = (y.val i + (N : ℤ)) % D := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, add_sub_add_right_eq_sub]
      exact sep _ x.prop _ y.prop i
    unfold q at hq
    have ht := Int.emod_add_mul_ediv (x.val i + (N : ℤ)) D
    rw [hm, hq, Int.emod_add_mul_ediv] at ht
    omega
  have hc : s.card ≤ (2*N/D+1)^n := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi
  refine (show (s.card : ℝ) ≤ ((↑(2*N/D + 1 : ℕ) : ℝ))^n by exact_mod_cast hc).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < D)).mpr
  have hh : (2*N/D + 1) * D ≤ 3*N := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self (2*N) D
    omega
  exact_mod_cast hh

private theorem power_step (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (k : ℝ)*x^k + (x+1)*x^k ≤ (x+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ x, pow_succ (x+1) (k+1)]
    nlinarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ x+1 by positivity),
      show 0 ≤ ((k : ℝ) + 1)*x^k by positivity]

private theorem reciprocal_step {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    1 / (x+1)^(k+1) + 1 / ((k:ℝ)*(x+1)^k) ≤ 1 / ((k:ℝ)*x^k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  rw [pow_succ]
  field_simp
  nlinarith only [power_step x hx.le k, pow_succ (x+1) k]

/-- A finite integral-test estimate with the exact constant 1/k. -/
theorem reciprocal_tail {j N k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ∑ p ∈ Finset.Ioc j N, 1 / (p : ℝ)^(k+1) ≤ 1 / ((k:ℝ)*(j:ℝ)^k) := by
  rcases le_or_gt j N with h|h
  · suffices (∑ p ∈ Finset.Ioc j N, 1 / (p : ℝ)^(k+1)) + 1 / ((k:ℝ)*(N:ℝ)^k) ≤
        1 / ((k:ℝ)*(j:ℝ)^k) from (le_add_of_nonneg_right (by positivity)).trans this
    induction N, h using Nat.le_induction with
    | base => simp
    | succ N h ih =>
      rw [Finset.sum_Ioc_succ_top h, Nat.cast_succ, add_assoc]
      have hx : (0:ℝ) < N := by exact_mod_cast hj.trans_le h
      exact (add_le_add_right (reciprocal_step hx hk) _).trans ih
  · rw [Finset.Ioc_eq_empty_of_le h.le, Finset.sum_empty]
    positivity

/-- One allowed residue class, with a coprime common divisor. -/
theorem residue_spacing {s : Finset (IV n)} {N M d : ℕ}
    (hM : 0 < M) (hd : 0 < d) (hN : M*d ≤ N) (cop : M.Coprime d)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ N)
    (same : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (M : ℤ) ∣ x i - y i)
    (div : ∀ x ∈ s, ∀ i, (d : ℤ) ∣ x i) :
    (s.card : ℝ) ≤ (3 * (N : ℝ) / M)^n * (1 / (d : ℝ)^n) := by
  have h := spacing (Nat.mul_pos hM hd) hN bounds (fun x hx y hy i => by
    rw [Int.ofNat_dvd_left]
    exact cop.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp (same x hx y hy i))
      (Int.ofNat_dvd_left.mp (dvd_sub (div x hx i) (div y hy i))))
  rw [Nat.cast_mul, ← div_div, div_pow] at h
  simpa only [div_eq_mul_inv, one_mul] using h

/-- A sum over residue classes or a union bound, allowing overlaps. -/
private theorem cover {ι : Type} {s : Finset (IV n)} (I : Finset ι)
    (E : ι → IV n → Prop) [∀ i, DecidablePred (E i)] (cost : ι → ℝ)
    (mem : ∀ x ∈ s, ∃ i ∈ I, E i x)
    (est : ∀ i ∈ I, ((s.filter (E i)).card : ℝ) ≤ cost i) :
    (s.card : ℝ) ≤ ∑ i ∈ I, cost i := by
  have hs : s ⊆ I.biUnion (fun i => s.filter (E i)) := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem x hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have le := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  exact (show (s.card : ℝ) ≤ ∑ i ∈ I, ((s.filter (E i)).card : ℝ) by
    exact_mod_cast le).trans (Finset.sum_le_sum est)

/-- Contribution from primes in (j,B] with BM ≤ N. The allowed
classes may overlap. Primes in this range must be coprime to M. -/
theorem medium_primes {s : Finset (IV n)} {N M j B k : ℕ} (hn : n = k+1)
    (hk : 0 < k) (hj : 0 < j) (hM : 0 < M) (hB : M*B ≤ N)
    (res : Finset (IV n))
    (classes : ∀ x ∈ s, ∃ z ∈ res, ∀ i, (M : ℤ) ∣ x i - z i)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ N)
    (bad : ∀ x ∈ s, ∃ p ∈ Finset.Ioc j B, M.Coprime p ∧ ∀ i, (p : ℤ) ∣ x i) :
    (s.card : ℝ) ≤ res.card * (3 * (N : ℝ) / M)^n / ((k:ℝ)*(j:ℝ)^k) := by
  let E (p : ℕ) (x : IV n) := M.Coprime p ∧ ∀ i, (p : ℤ) ∣ x i
  let f (p : ℕ) := (3 * (N : ℝ) / M)^n * (1 / (p : ℝ)^n)
  have est (p : ℕ) (hp : p ∈ Finset.Ioc j B) :
      ((s.filter (E p)).card : ℝ) ≤ res.card * f p := by
    let F (z x : IV n) := ∀ i, (M : ℤ) ∣ x i - z i
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply cover res F (fun _ => f p) (fun x hx => classes x (Finset.mem_filter.mp hx).1)
    intro z _
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hp
    by_cases hc : M.Coprime p
    · apply residue_spacing hM (hj.trans lo) ((Nat.mul_le_mul_left M hi).trans hB) hc
      · exact fun x hx => bounds x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      · intro x hx y hy i
        have dx : (M : ℤ) ∣ x i - z i := (Finset.mem_filter.mp hx).2 i
        have dy : (M : ℤ) ∣ y i - z i := (Finset.mem_filter.mp hy).2 i
        simpa only [sub_sub_sub_cancel_right] using dvd_sub dx dy
      · exact fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2
    · have empty : s.filter (E p) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ h => hc h.1
      rw [empty,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
      unfold f
      positivity
  have le := cover (Finset.Ioc j B) E (fun p => (res.card : ℝ) * f p) bad est
  refine le.trans ?_
  simp only [f, ← Finset.mul_sum]
  rw [← mul_assoc]
  subst n
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (reciprocal_tail (N := B) hj hk)
    (show 0 ≤ (res.card : ℝ)*(3 * (N : ℝ) / M)^(k+1) by positivity)

/-- The full two-range primitive loss. For the height sieve, use k = 8,
j = 3000 and B = N / M. The hypotheses only involve the original set,
the residue cover and the allowed prime divisors. -/
theorem primitive_loss {s : Finset (IV n)} {N M j B k : ℕ} (hn : n = k+1)
    (hk : 0 < k) (hj : 0 < j) (hM : 0 < M) (hB : M*B ≤ N) (hb : 0 < B)
    (res : Finset (IV n))
    (classes : ∀ x ∈ s, ∃ z ∈ res, ∀ i, (M : ℤ) ∣ x i - z i)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ N)
    (nz : ∀ x ∈ s, x ≠ 0)
    (sieve : ∀ x ∈ s, ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ x i) → j < p ∧ M.Coprime p) :
    (s.card : ℝ) - (primitive s).card ≤
      res.card * (3 * (N : ℝ) / M)^n / ((k:ℝ)*(j:ℝ)^k) +
      (3 * (N : ℝ))^n / ((k:ℝ)*(B:ℝ)^k) := by
  let t := s.filter fun x => content x ≠ 1
  let E (x : IV n) := ∃ p ∈ Finset.Ioc j B, M.Coprime p ∧ ∀ i, (p : ℤ) ∣ x i
  have h₁ := medium_primes (s := t.filter E) hn hk hj hM hB res
    (fun x hx => classes x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    (fun x hx => bounds x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have h₂ : ((t.filter fun x => ¬ E x).card : ℝ) ≤
      (3 * (N : ℝ))^n / ((k:ℝ)*(B:ℝ)^k) := by
    have div (x) (hx : x ∈ t.filter fun x => ¬ E x) :
        ∃ p ∈ Finset.Ioc B N, Nat.Coprime 1 p ∧ ∀ i, (p : ℤ) ∣ x i := by
      obtain ⟨mem, ne⟩ := Finset.mem_filter.mp hx
      obtain ⟨xs, hne⟩ := Finset.mem_filter.mp mem
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
      have hpx (i : Fin n) : (p : ℤ) ∣ x i :=
        dvd_trans (Int.ofNat_dvd.mpr hd) (content_dvd x i)
      obtain ⟨gt,cop⟩ := sieve x xs p hp hpx
      have high : B < p := lt_of_not_ge fun h => ne ⟨p,Finset.mem_Ioc.mpr ⟨gt,h⟩,cop,hpx⟩
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz x xs)
      have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.ofNat_dvd_left.mp (hpx i))
      exact ⟨p,Finset.mem_Ioc.mpr ⟨high,le.trans (bounds x xs i)⟩, Nat.coprime_one_left p,hpx⟩
    have h := medium_primes hn hk hb (Nat.zero_lt_one) (le_of_eq (one_mul N))
      ({0} : Finset (IV n)) (fun _ _ => ⟨0, by simp, by simp⟩)
      (fun x hx => bounds x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) div
    simpa only [Finset.card_singleton, Nat.cast_one, div_one, one_mul] using h
  have card₁ : (primitive s).card + t.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (fun x => content x = 1)
  have card₂ := Finset.card_filter_add_card_filter_not (s := t) E
  rw [← card₁, Nat.cast_add, add_sub_cancel_left, ← card₂, Nat.cast_add]
  exact add_le_add h₁ h₂

/-- The two exact constants in the manuscript, with density computed
from the number of residue classes divided by M⁹. -/
theorem sieve_loss_nine {s : Finset (IV 9)} {N M : ℕ} (hM : 0 < M) (hN : M ≤ N)
    (res : Finset (IV 9))
    (classes : ∀ x ∈ s, ∃ z ∈ res, ∀ i, (M : ℤ) ∣ x i - z i)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ N)
    (nz : ∀ x ∈ s, x ≠ 0)
    (sieve : ∀ x ∈ s, ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ x i) → 3000 < p ∧ M.Coprime p) :
    (s.card : ℝ) - (primitive s).card ≤
      ((res.card : ℝ) / (M:ℝ)^9 * (3^9 / (8*3000^8)) +
      3^9 / (8*(↑(N/M : ℕ) : ℝ)^8)) * (N:ℝ)^9 := by
  have h := primitive_loss (k := 8) rfl (by decide) (by decide : 0 < 3000) hM
    (Nat.mul_div_le N M) (Nat.div_pos hN hM) res classes bounds nz sieve
  refine h.trans_eq ?_
  rw [div_pow, mul_pow]
  push_cast
  ring

end FiniteBorsuk.RealSharp
