module

public import FiniteBorsuk.RealCenters

/-!
# Actual congruence-filtered lists at order nine

Choose N = 16 M (r+1), where M is the product of prime powers at
the fixed precision. The cube [N/4,5N/16)^9 is inside the annulus.
In each coordinate the interval contains r+1 lifts of any fixed
residue modulo M. We use just one chart point to bound the list size.
-/

@[expose] public noncomputable section
open Filter
open scoped Classical
namespace FiniteBorsuk.RealTransfer.System

attribute [local instance] primeFact

def radius (j r : ℕ) := 16 * modulus j * (r+1)

theorem radius_pos (j r : ℕ) : 0 < radius j r :=
  Nat.mul_pos (Nat.mul_pos (by decide) (modulus_pos _)) (Nat.succ_pos _)

theorem radius_tendsto (j : ℕ) : Tendsto (radius j) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro r
  exact (Nat.le_succ r).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (modulus_pos j)))

def interval (j r : ℕ) : Finset ℤ := Finset.Icc (-(radius j r : ℤ)) (radius j r : ℤ)

theorem in_box {j r : ℕ} (i : ℤ) (h : i ∈ interval j r) : |(i : ℝ)| ≤ radius j r := by
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h
  exact abs_le.mpr ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

variable (A : System 9)

def admissible (j : ℕ) (x : Fin 9 → ℤ) : Prop :=
  ∃ b : A.Params, ∀ p : primesThrough j, ∀ i,
    (x i : ZMod (p.val.val ^ j)) =
      PadicInt.toZModPow j ((A p.val).plane.chart (b p.val) i)

def normSq (x : Fin 9 → ℤ) : ℤ := ∑ i, x i ^ 2

def lattice (j r : ℕ) : Finset (Fin 9 → ↥(interval j r)) :=
  Finset.univ.filter fun x =>
    let v := fun i => (x i).val
    (radius j r : ℤ)^2 ≤ 4 * normSq v ∧ normSq v ≤ (radius j r : ℤ)^2 ∧ A.admissible j v

theorem crt (j : ℕ) (b : A.Params) (i : Fin 9) :
    ∃ a : ℕ, a < modulus j ∧ ∀ p : primesThrough j,
      (a : ZMod (p.val.val ^ j)) = PadicInt.toZModPow j ((A p.val).plane.chart (b p.val) i) := by
  let s (p : Nat.Primes) := p.val ^ j
  let v (p : Nat.Primes) := (PadicInt.toZModPow j ((A p).plane.chart (b p) i)).val
  have hp : Set.Pairwise (primesThrough j : Set Nat.Primes) (fun p q => (s p).Coprime (s q)) := by
    intro p _ q _ hne
    exact ((Nat.coprime_primes p.prop q.prop).mpr (fun h => hne (Subtype.ext h))).pow _ _
  have hs (p : Nat.Primes) (_ : p ∈ primesThrough j) : s p ≠ 0 := pow_ne_zero j p.prop.ne_zero
  let a := Nat.chineseRemainderOfFinset v s (primesThrough j) hs hp
  refine ⟨a.val, ?_, fun p => ?_⟩
  · have h := Nat.chineseRemainderOfFinset_lt_prod v s hs hp
    rw [Finset.prod_subtype (primesThrough j) (p := fun p => p ∈ primesThrough j)
      (fun _ => Iff.rfl)] at h
    exact h
  · exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mpr (a.prop p.val p.prop)).trans
      (ZMod.natCast_zmod_val _)

private theorem cube_norm {u : ℤ} (hu : 0 ≤ u) (x : Fin 9 → ℤ)
    (hx : ∀ i, 4*u ≤ x i ∧ x i ≤ 5*u) :
    (16*u)^2 ≤ 4 * normSq x ∧ normSq x ≤ (16*u)^2 := by
  have ha : ∑ _i : Fin 9, (4*u)^2 ≤ normSq x :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by omega) (hx i).1 _)
  have hb : normSq x ≤ ∑ _i : Fin 9, (5*u)^2 :=
    Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by have := (hx i).1; omega) (hx i).2 _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at ha hb
  constructor <;> nlinarith [sq_nonneg u]

theorem lattice_card (j r : ℕ) : (r+1)^9 ≤ (A.lattice j r).card := by
  choose a ha he using A.crt j 0
  let m := modulus j
  let u := m * (r+1)
  have hm : 0 < m := modulus_pos j
  have hr : radius j r = 16*u := by unfold u radius m; ring
  let x (w : Fin 9 → Fin (r+1)) (i : Fin 9) := 4*u + m * (w i).val + a i
  have hbound (w : Fin 9 → Fin (r+1)) (i : Fin 9) :
      4*u ≤ x w i ∧ x w i ≤ 5*u := by
    have hh : m * ((w i).val + 1) ≤ u := Nat.mul_le_mul_left _ (w i).isLt
    rw [Nat.mul_add, Nat.mul_one] at hh
    have : a i < m := ha i
    unfold x
    omega
  let g (w : Fin 9 → Fin (r+1)) (i : Fin 9) : ↥(interval j r) :=
    ⟨(x w i : ℤ), Finset.mem_Icc.mpr (by have := hbound w i; omega)⟩
  have hmem (w : Fin 9 → Fin (r+1)) : g w ∈ A.lattice j r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn := cube_norm (u := (u : ℤ)) (by positivity) (fun i => (x w i : ℤ))
      (fun i => by exact_mod_cast hbound w i)
    have hr' : (radius j r : ℤ) = 16 * u := by exact_mod_cast hr
    refine ⟨hr'.symm ▸ hn.1, hr'.symm ▸ hn.2, 0, ?_⟩
    intro p i
    have hdiv : p.val.val^j ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    change ((↑(x w i) : ℤ) : ZMod (p.val.val ^ j)) = _
    rw [Int.cast_natCast]
    simp only [x, u, Nat.cast_add, Nat.cast_mul, hz, zero_mul, mul_zero,
      zero_add, he i p]
  have hi : Function.Injective g := by
    intro v w hv
    funext i
    have ht : x v i = x w i := by
      exact_mod_cast (show (x v i : ℤ) = (x w i : ℤ) from congrArg Subtype.val (congrFun hv i))
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (Nat.add_right_cancel ht)))
  have h := Fintype.card_le_of_injective (fun w => (⟨g w, hmem w⟩ : ↥(A.lattice j r)))
    (fun v w eq => hi (congrArg Subtype.val eq))
  simpa [Fintype.card_fun] using h

theorem lattice_pos (j r : ℕ) : 0 < (A.lattice j r).card :=
  lt_of_lt_of_le (by positivity) (A.lattice_card j r)

end FiniteBorsuk.RealTransfer.System
