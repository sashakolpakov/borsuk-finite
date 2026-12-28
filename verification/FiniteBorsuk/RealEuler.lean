module

public import FiniteBorsuk.RealDiagonal
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith

/-!
# A uniform lower bound for products of the local incidence weights
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open scoped Classical

def factor (p : ℕ) : ℝ := ((p : ℝ)^2 - 1) / (p : ℝ)^2

theorem factor_nonneg {p : ℕ} (h : 2 ≤ p) : 0 ≤ factor p := by
  have h' : (2 : ℝ) ≤ p := by exact_mod_cast h
  exact div_nonneg (by nlinarith) (sq_nonneg _)

theorem factor_le_one {p : ℕ} (h : 2 ≤ p) : factor p ≤ 1 := by
  have h' : (2 : ℝ) ≤ p := by exact_mod_cast h
  rw [factor, div_le_iff₀ (by positivity)]
  linarith

theorem factor_telescope (m : ℕ) :
    ∏ p ∈ Finset.Icc 2 (m+1), factor p = ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero => norm_num [Finset.Icc_eq_empty_of_lt]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ih, factor]
    push_cast
    field_simp
    ring

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

theorem factor_product (S : Finset Nat.Primes) : 1 / 2 ≤ ∏ p ∈ S, factor p.val := by
  let T := S.image (fun p => p.val)
  let m := T.sup id
  have hsub : T ⊆ Finset.Icc 2 (m+1) := by
    intro k hk
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨p.prop.two_le,
      (show p.val ≤ m from Finset.le_sup (f := id) hk).trans (Nat.le_succ m)⟩
  have hp : ∏ p ∈ T, factor p = ∏ p ∈ S, factor p.val :=
    Finset.prod_image (Nat.Primes.coe_nat_injective.injOn)
  rw [← hp]
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    (fun _ h => factor_nonneg (Finset.mem_Icc.mp h).1)
    (fun _ h _ => factor_le_one (Finset.mem_Icc.mp h).1))
  rw [factor_telescope, le_div_iff₀ (by positivity)]
  linarith

def loss (n p k : ℕ) : ℕ := (p^k * if p = 2 then 4 else 1)^n

theorem loss_pos (n k : ℕ) (p : Nat.Primes) : 0 < (loss n p.val k : ℝ) := by
  have h : 0 < p.val := p.prop.pos
  unfold loss
  split <;> positivity

namespace LocalPlane

variable {p n j : ℕ} [hp : Fact p.Prime] (A : LocalPlane p n)

def weight (j k : ℕ) : ℝ :=
  ((p^j : ℕ) : ℝ) * (A.count j k : ℝ) / Fintype.card (A.reduce j).L

theorem weight_lower (hj : 0 < j) (k : ℕ) :
    factor p ≤ (loss n p k : ℝ) * A.weight j k := by
  have hp' := hp.out.pos
  have h : (p^2 - 1) * Fintype.card (A.reduce j).L ≤
      p^2 * (p^j * (loss n p k * A.count j k)) := by
    by_cases h : p = 2
    · apply (Nat.mul_le_mul_left (p^2 - 1) (A.even_count hj k h)).trans
      simp only [loss, ite_eq_left h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · simpa only [loss, ite_eq_right h, mul_one] using A.odd_count hj k h
  have hc : 0 < (Fintype.card (A.reduce j).L : ℝ) := by positivity
  have ht : 1 ≤ p^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp'.ne')
  have h' : ((p : ℝ)^2 - 1) * Fintype.card (A.reduce j).L ≤
      (p : ℝ)^2 * ((p^j : ℕ) * ((loss n p k : ℝ) * A.count j k)) := by
    exact_mod_cast h
  rw [weight, ← mul_div_assoc, factor, div_le_div_iff₀ (by positivity) hc]
  refine h'.trans_eq ?_
  ring

end LocalPlane

abbrev System (n : ℕ) := ∀ p : Nat.Primes, LocalPlane p.val n

theorem exists_system {n : ℕ} (hn : 7 ≤ n) : Nonempty (System n) :=
  ⟨fun _ => Classical.choice (exists_local_plane hn)⟩

def binaryPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- Uniform mass for a fixed cylinder of parameter differences. Its
p-component requires divisibility by p^(k p), in addition to the equation
2Q=0 at precision j. The finite set K contains the binary prime and all
nonzero exponents. The constant is independent of both S and j. -/
theorem uniform_mass {n : ℕ} (A : System n) (K : Finset Nat.Primes) (h2 : binaryPrime ∈ K)
    (k : Nat.Primes → ℕ) (hk : ∀ p, p ∉ K → k p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ), 0 < j → ∀ S : Finset Nat.Primes, K ⊆ S →
      c ≤ ∏ p ∈ S, (A p).weight j (k p) := by
  let D (p : Nat.Primes) := (loss n p.val (k p) : ℝ)
  have hd : 0 < ∏ p ∈ K, D p := Finset.prod_pos fun p _ => loss_pos _ _ _
  refine ⟨(1 / 2) / (∏ p ∈ K, D p), by positivity, ?_⟩
  intro j hj S hS
  have he : ∏ p ∈ K, D p = ∏ p ∈ S, D p := by
    apply Finset.prod_subset hS
    intro p _ h
    have hne : p.val ≠ 2 := fun he => h ((Subtype.ext he : p = binaryPrime).symm ▸ h2)
    simp [D, loss, hk p h, hne]
  rw [div_le_iff₀ hd, mul_comm, he, ← Finset.prod_mul_distrib]
  exact (factor_product S).trans (Finset.prod_le_prod₀ (fun p _ => factor_nonneg p.prop.two_le)
    (fun p _ => (A p).weight_lower hj _))

end FiniteBorsuk.RealTransfer
