module

public import FiniteBorsuk.HurwitzDiagonal
public import Mathlib.Tactic.FinCases

/-!
# Coherent rank-five frames and their uniform product bound

Choose the two scalar vectors over the p-adic integers just once.
Their reductions at every level admit the finite counting witnesses.
The product estimate allows a fixed loss for unit congruences at the
finitely many primes of the neighborhood under consideration.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local
open FiniteBorsuk.RealTransfer (factor factor_nonneg factor_product loss loss_pos binaryPrime)
open scoped Quaternion Classical

variable {p : ℕ} [Fact p.Prime]

def reduced (j : ℕ) (x : Fin 5 → ℤ_[p]) : Fin 5 → ℍ[ZMod (p^j)] :=
  scalar (fun i => PadicInt.toZModPow j (x i))

structure IntegralFrame (p : ℕ) [Fact p.Prime] where
  u : Fin 5 → ℤ_[p]
  v : Fin 5 → ℤ_[p]
  hyp : ∀ j, Hyperbolic (reduced j u) (reduced j v)
  odd : ∀ j, p ≠ 2 → Nonempty (Odd (reduced j u) (reduced j v))
  even : ∀ j, p = 2 → Nonempty (Dyadic (reduced j u) (reduced j v))

private theorem odd_integral (hp : p ≠ 2) : Nonempty (IntegralFrame p) := by
  obtain ⟨a,b,hab⟩ := RealTransfer.odd_squares hp
  obtain ⟨c,hc⟩ := isUnit_iff_dvd_one.mp (RealTransfer.two_unit hp)
  let u : Fin 5 → ℤ_[p] := ![1,a,b,0,0]
  let v : Fin 5 → ℤ_[p] := ![1-c,-c*a,-c*b,0,0]
  let f (j : ℕ) := PadicInt.toZModPow (p := p) j
  have hu (j : ℕ) : reduced j u = Uodd (f j a) (f j b) := by
    funext i
    fin_cases i <;> simp [reduced, u, scalar, Uodd, f]
  have hv (j : ℕ) : reduced j v = Vodd (f j a) (f j b) (f j c) := by
    funext i
    fin_cases i <;> simp [reduced, v, scalar, Vodd, f]
  have ha (j : ℕ) : (f j a)^2+(f j b)^2 = -1 := by
    simpa only [map_add, map_pow, map_neg, map_one] using congrArg (f j) hab
  refine ⟨⟨u,v,?_,?_,fun _ e => False.elim (hp e)⟩⟩
  · intro j
    rw [hu, hv]
    exact odd_pair (ha j) (by simpa [map_ofNat] using congrArg (f j) hc.symm)
  · intro j _
    rw [hu, hv]
    exact ⟨oddFrame _ _ _ (ha j)⟩

private theorem dyadic_integral : Nonempty (IntegralFrame 2) := by
  obtain ⟨t,ht⟩ := dyadic_root
  obtain ⟨c,hc⟩ := dyadic_inverse t
  let b := 1+4*t
  have hb : b^2 + 7 = 0 := by unfold b; linear_combination 8 * ht
  let u : Fin 5 → ℤ_[2] := ![b,1,1,1,2]
  let v : Fin 5 → ℤ_[2] := ![c-b*c^2,-c^2,-c^2,-c^2,c-2*c^2]
  let f (j : ℕ) := PadicInt.toZModPow (p := 2) j
  have hu (j : ℕ) : reduced j u = U₂ (f j b) := by
    funext i
    fin_cases i <;> simp [reduced, u, scalar, U₂, f, map_ofNat]
  have hv (j : ℕ) : reduced j v = V₂ (f j b) (f j c) := by
    funext i
    fin_cases i <;> simp [reduced, v, scalar, V₂, f, map_ofNat]
  refine ⟨⟨u,v,?_,fun _ e => False.elim (e rfl),?_⟩⟩
  · intro j
    rw [hu, hv]
    apply dyadic_pair
    · simpa [map_ofNat] using congrArg (f j) hb
    · change (b + 2) * c = 1 at hc
      simpa [map_ofNat] using congrArg (f j) hc
  · intro j _
    rw [hu, hv]
    exact ⟨dyadicFrame _ _ (f j t) (by simpa [map_ofNat] using congrArg (f j) ht)⟩

theorem frames_exist (p : ℕ) [Fact p.Prime] : Nonempty (IntegralFrame p) := by
  by_cases he : p = 2
  · subst p
    exact dyadic_integral
  · exact odd_integral he

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

abbrev System := ∀ p : Nat.Primes, IntegralFrame p.val

theorem exists_system : Nonempty System := ⟨fun _ => Classical.choice (frames_exist _)⟩

/-- A restricted set of places costs at most a fixed constant. The
parameter m permits extra unit congruences as well as scalar restrictions. -/
theorem product_bound (W : Nat.Primes → ℕ → ℕ → ℝ) (m : ℕ)
    (hw : ∀ (p : Nat.Primes) (j k : ℕ), 0 < j → k ≤ j →
      factor p.val ≤ (loss 20 p.val k : ℝ) * ((p.val^k : ℕ) : ℝ)^m * W p j k)
    (K : Finset Nat.Primes) (h2 : binaryPrime ∈ K)
    (k : Nat.Primes → ℕ) (hk : ∀ p, p ∉ K → k p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 0 < j → (∀ p ∈ K, k p ≤ j) →
      ∀ S : Finset Nat.Primes, K ⊆ S → c ≤ ∏ p ∈ S, W p j (k p) := by
  let D (p : Nat.Primes) := (loss 20 p.val (k p) : ℝ) * ((p.val^(k p) : ℕ) : ℝ)^m
  have hd : 0 < ∏ p ∈ K, D p := by
    refine Finset.prod_pos fun p _ => mul_pos (loss_pos _ _ _) ?_
    have hp := p.prop.pos
    positivity
  refine ⟨(1 / 2) / (∏ p ∈ K, D p), by positivity, ?_⟩
  intro j hj hjk S hS
  have he : ∏ p ∈ K, D p = ∏ p ∈ S, D p := by
    apply Finset.prod_subset hS
    intro p _ h
    have hne : p.val ≠ 2 := fun he => h ((Subtype.ext he : p = binaryPrime).symm ▸ h2)
    simp [D, loss, hk p h, hne]
  rw [div_le_iff₀ hd, mul_comm, he, ← Finset.prod_mul_distrib]
  apply (factor_product S).trans
  refine Finset.prod_le_prod₀ (fun p _ => factor_nonneg p.prop.two_le) fun p _ => hw p j _ hj ?_
  by_cases h : p ∈ K
  · exact hjk p h
  · rw [hk p h]; exact Nat.zero_le _


local instance residues (p : ℕ) [Fact p.Prime] (j : ℕ) : Fintype ℍ[ZMod (p^j)] :=
  Fintype.ofEquiv _ (Quaternion.equivTuple _).symm

def IntegralFrame.mass (A : IntegralFrame p) (j k : ℕ) : ℝ :=
  localWeight (reduced j A.u) (reduced j A.v) k

/-- Exact order-five local charts, with one constant valid for every
sufficient precision and every finite set of participating primes. -/
theorem uniform_mass (A : System) (K : Finset Nat.Primes) (h2 : binaryPrime ∈ K)
    (k : Nat.Primes → ℕ) (hk : ∀ p, p ∉ K → k p = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 0 < j → (∀ p ∈ K, k p ≤ j) →
      ∀ S : Finset Nat.Primes, K ⊆ S → c ≤ ∏ p ∈ S, (A p).mass j (k p) := by
  apply product_bound (fun p j k => (A p).mass j k) 0 _ K h2 k hk
  intro p j k hj _
  rw [pow_zero, mul_one, IntegralFrame.mass]
  exact weight_lower hj k ((A p).odd j) ((A p).even j)

end FiniteBorsuk.Hurwitz.Chart.Local
