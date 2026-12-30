module

public import FiniteBorsuk.RealSharpGrid
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# The two sieve conditions and the negligible deletion cost

The fixed null vector v evaluates to 1 on the entire chart. This
both excludes common prime divisors and fixes the sign modulo 4.
The precision-dependent cutoff M^d j in the second range of the
sieve can be very large. It is held fixed in the first limit.
-/

@[expose] public noncomputable section
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension] (A : System d)
attribute [local instance] primeFact

theorem eval_v {j : ℕ} {x : IV d} (hx : A.admissible j x) (p : primesThrough j) :
    (fun i => (x i : ZMod (p.val.val ^ j))) ⬝ᵥ
      (fun i => PadicInt.toZModPow j ((A p.val).plane.v i)) = 1 := by
  obtain ⟨b,hb⟩ := hx
  have h := congrArg (PadicInt.toZModPow j)
    ((A p.val).plane.chart_v (b p.val))
  simpa only [dotProduct, hb p, map_sum, map_mul, map_one] using h

theorem admissible_sign {j : ℕ} (hj : 2 ≤ j) {x y : IV d}
    (hx : A.admissible j x) (hy : A.admissible j y) : x ≠ -y := by
  intro he
  let p : primesThrough j := ⟨binaryPrime,by
    rw [primesThrough, Set.Finite.mem_toFinset]
    exact hj⟩
  have hn : (fun i => (x i : ZMod (p.val.val ^ j))) =
      -(fun i => (y i : ZMod (p.val.val ^ j))) := by
    funext i
    simp only [he,Pi.neg_apply,Int.cast_neg]
  have hv := A.eval_v hx p
  rw [hn,neg_dotProduct,A.eval_v hy p] at hv
  have htwo : 2^j ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff 2 (2^j)).mp
    change ((2:ℕ) : ZMod (p.val.val^j)) = 0
    rw [Nat.cast_ofNat,← one_add_one_eq_two,← eq_neg_iff_add_eq_zero]
    exact hv.symm
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  exact absurd (hpow.trans (Nat.le_of_dvd (by decide) htwo)) (by decide)

theorem admissible_sieve {j : ℕ} (hj : 0 < j) {x : IV d}
    (hx : A.admissible j x) (q : ℕ) (hq : q.Prime)
    (hd : ∀ i, (q : ℤ) ∣ x i) : j < q ∧ (modulus j).Coprime q := by
  have gt : j < q := by
    by_contra! h
    let prime : Nat.Primes := ⟨q,hq⟩
    let p : primesThrough j := ⟨prime,by
      rw [primesThrough,Set.Finite.mem_toFinset]
      exact h⟩
    let π := ZMod.castHom (dvd_pow_self q hj.ne') (ZMod q)
    have he : ∀ i, (x i : ZMod q) = 0 :=
      fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd i)
    have hπ := congrArg π (A.eval_v hx p)
    have : Fact q.Prime := ⟨hq⟩
    have hz : (0 : ZMod q) = 1 := by
      simpa only [dotProduct, map_one, map_sum, map_mul, map_intCast, he, zero_mul,
        Finset.sum_const_zero] using hπ
    exact zero_ne_one hz
  refine ⟨gt,Nat.coprime_prod_left_iff.mpr ?_⟩
  intro p _
  have elem (a : Nat.Primes) (ha : a ∈ primesThrough j) : a.val ≤ j := by
    rw [primesThrough,Set.Finite.mem_toFinset] at ha
    exact ha
  have hp := elem p.val p.prop
  exact ((Nat.coprime_primes p.val.prop hq).mpr (lt_of_le_of_lt hp gt).ne).pow_left _

def liftedResidues (j : ℕ) : Finset (IV d) :=
  (A.goodResidues j).image fun a i => ((a i).val : ℤ)

theorem admissible_lift {j : ℕ} {x : IV d} (hx : A.admissible j x) :
    ∃ z ∈ A.liftedResidues j, ∀ i, (modulus j : ℤ) ∣ x i - z i := by
  let m := modulus j
  have : NeZero m := ⟨(modulus_pos j).ne'⟩
  let a (i : Fin d) : Fin m := ⟨(x i : ZMod m).val,ZMod.val_lt _⟩
  have hdiv (i) : (m : ℤ) ∣ x i - ↑(a i).val := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast]
    exact ZMod.natCast_zmod_val (x i : ZMod m)
  refine ⟨_, Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩,hdiv⟩
  obtain ⟨b,hb⟩ := hx
  refine ⟨b,fun p i => ?_⟩
  rw [← hb p i,ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (show p.val.val^j ∣ m from
    Finset.dvd_prod_of_mem _ (Finset.mem_univ p))) (hdiv i)

omit [Dimension] in
private theorem coarse_div {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    {X : ℝ} (hX : 0 ≤ X) :
    X / ((k:ℝ)*(j:ℝ)^k) ≤ X / j := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  apply div_le_div_of_nonneg_left hX (by positivity)
  exact (le_self_pow₀ hj' hk.ne').trans (le_mul_of_one_le_left (by positivity) hk')

/-- A bound independent of the chart, with the radius parameter taken
large at each fixed congruence precision. -/
theorem loss_bound {s : Finset (IV d)} {j r : ℕ} (hj : 0 < j)
    (hr : (modulus j)^d*j ≤ r+1)
    (card : (A.goodResidues j).card * (r+1)^d ≤ s.card)
    (bounds : ∀ x ∈ s, ∀ i, (x i).natAbs ≤ radius j r)
    (nz : ∀ x ∈ s, x ≠ 0)
    (adm : ∀ x ∈ s, A.admissible j x) :
    (s.card : ℝ) - (primitive s).card ≤
      (2 * (3 * (↑(8*d : ℕ) : ℝ))^d / j) * s.card := by
  let M := modulus j
  have hm : 0 < M := modulus_pos j
  let B := M^d*j
  have hb : 0 < B := by unfold B; positivity
  have hB : M*B ≤ radius j r := by
    rw [radius,mul_assoc]
    have hd : 0 < 8*d := Nat.mul_pos (by decide) (by have := d_ge; omega)
    exact (Nat.mul_le_mul_left M hr).trans (Nat.le_mul_of_pos_left _ hd)
  let k := d - 1
  have hd := d_ge
  have hk : 0 < k := by unfold k; omega
  have h := primitive_loss (j := j) (by unfold k; omega : d = k+1) hk hj hm hB hb
    (A.liftedResidues j) (fun x hx => A.admissible_lift (adm x hx)) bounds nz
    (fun x hx => A.admissible_sieve hj (adm x hx))
  let C : ℝ := (3 * (↑(8*d : ℕ) : ℝ))^d
  have hC : 0 ≤ C := by unfold C; positivity
  have hM : (M:ℝ) ≠ 0 := by positivity
  have he : 3 * (radius j r : ℝ) = (3 * (↑(8*d : ℕ) : ℝ)) * M * (↑(r+1 : ℕ) : ℝ) := by
    rw [radius,Nat.cast_mul,Nat.cast_mul]
    ring
  have hres : (A.liftedResidues j).card * (r+1)^d ≤ s.card :=
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans card
  have hs : (r+1)^d ≤ s.card :=
    (Nat.le_mul_of_pos_left _ (A.goodResidues_pos j)).trans card
  have h₁ : ((A.liftedResidues j).card:ℝ) *
        (3 * (radius j r : ℝ) / M)^d / j ≤ C * s.card / j := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h₀ : 3 * (radius j r : ℝ) / M = (3 * (↑(8*d : ℕ) : ℝ)) * (↑(r+1 : ℕ) : ℝ) := by
      rw [he]
      field_simp
    rw [h₀,mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hres) hC
  have h₂ : (3 * (radius j r : ℝ))^d / B ≤ C * s.card / j := by
    rw [he,mul_pow,mul_pow _ (M:ℝ),show (B:ℝ) = (M:ℝ)^d*j by unfold B; simp]
    have hc : C * (↑(r+1 : ℕ) : ℝ)^d ≤ C * s.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hC
    change C * (M:ℝ)^d * _ / _ ≤ _
    apply le_trans _ (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))
    exact le_of_eq (by field_simp)
  refine h.trans ((add_le_add ((coarse_div hk hj (by positivity)).trans h₁)
    ((coarse_div hk hb (by positivity)).trans h₂)).trans_eq ?_)
  change C * (s.card:ℝ) / j + _ = 2 * C / j * _
  ring

end FiniteBorsuk.RealSharp.System
