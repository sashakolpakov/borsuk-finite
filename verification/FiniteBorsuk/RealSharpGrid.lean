module

public import FiniteBorsuk.RealCenters
public import FiniteBorsuk.RealSharpLines

/-!
# Annular grids for all real orders at least seven

Use N = 8d M (r+1). An interval of length M (r+1) in each
coordinate is sufficient to lift every allowed residue many times.
Place this cube next to the first coordinate axis so that the radial
inequalities hold in arbitrary dimension.
-/

@[expose] public noncomputable section
open Filter
open scoped Classical
namespace FiniteBorsuk.RealSharp

/-- A common dimension for the arithmetic and angular parts of the proof. -/
class Dimension where
  dim : ℕ
  lower : 7 ≤ dim

abbrev d [D : Dimension] := D.dim
theorem d_ge [D : Dimension] : 7 ≤ d := D.lower
instance [Dimension] : NeZero d := ⟨by have := d_ge; omega⟩

abbrev System := FiniteBorsuk.RealTransfer.System

namespace System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact

def radius (j r : ℕ) := (8*d) * modulus j * (r+1)

theorem radius_pos (j r : ℕ) : 0 < radius j r :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by have := d_ge; omega)) (modulus_pos _)) (Nat.succ_pos _)

theorem radius_tendsto (j : ℕ) : Tendsto (radius j) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro r
  exact (Nat.le_succ r).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (by have := d_ge; omega)) (modulus_pos j)))

def interval (j r : ℕ) : Finset ℤ := Finset.Icc (-(radius j r : ℤ)) (radius j r : ℤ)

theorem in_box {j r : ℕ} (i : ℤ) (h : i ∈ interval j r) : |(i : ℝ)| ≤ radius j r := by
  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp h
  exact abs_le.mpr ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

variable (A : System d)

def admissible (j : ℕ) (x : Fin d → ℤ) : Prop :=
  ∃ b : A.Params, ∀ p : primesThrough j, ∀ i,
    (x i : ZMod (p.val.val ^ j)) =
      PadicInt.toZModPow j ((A p.val).plane.chart (b p.val) i)

def normSq (x : Fin d → ℤ) : ℤ := ∑ i, x i ^ 2

def lattice (j r : ℕ) : Finset (Fin d → ↥(interval j r)) :=
  Finset.univ.filter fun x =>
    let v := fun i => (x i).val
    (radius j r : ℤ)^2 ≤ 4 * normSq v ∧ normSq v ≤ (radius j r : ℤ)^2 ∧ A.admissible j v

theorem crt (j : ℕ) (b : A.Params) (i : Fin d) :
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

private theorem cube_norm {u : ℤ} (hu : 0 ≤ u) (x : IV d)
    (hx : ∀ i, (if i = 0 then 4*(d:ℤ)*u else 0) ≤ x i ∧
      x i ≤ (if i = 0 then 4*(d:ℤ)*u else 0) + u) :
    (8*(d:ℤ)*u)^2 ≤ 4 * normSq x ∧ normSq x ≤ (8*(d:ℤ)*u)^2 := by
  have h₁ : (4*(d:ℤ)*u)^2 ≤ normSq x := by
    have h := (hx 0).1
    rw [ite_eq_left rfl] at h
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ 0))
  have h₂ : normSq x ≤ ∑ i : Fin d, (u^2 +
      if i = 0 then ((4*(d:ℤ)+1)*u)^2 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨lo,hi⟩ := hx i
    split
    next h =>
      rw [ite_eq_left h] at lo hi
      exact (pow_le_pow_left₀ ((show 0 ≤ 4*(d:ℤ)*u by positivity).trans lo)
        (show x i ≤ (4*(d:ℤ)+1)*u by linarith) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    next h =>
      rw [ite_eq_right h] at lo hi
      rw [add_zero]
      exact pow_le_pow_left₀ lo (by simpa only [zero_add] using hi) _
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h₂
  have hd : (7:ℤ) ≤ d := by exact_mod_cast d_ge
  have h₃ : (d:ℤ) + (4*(d:ℤ)+1)^2 ≤ (8*(d:ℤ))^2 := by nlinarith
  constructor
  · linarith only [h₁]
  · exact h₂.trans (by linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg u)])

def goodResidues (j : ℕ) : Finset (Fin d → Fin (modulus j)) :=
  Finset.univ.filter fun a => A.admissible j (fun i => ((a i).val : ℤ))

theorem goodResidues_pos (j : ℕ) : 0 < (A.goodResidues j).card := by
  choose a ha he using A.crt j 0
  apply Finset.card_pos.mpr
  refine ⟨fun i => ⟨a i,ha i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,?_⟩⟩
  intro p i
  simp only [Int.cast_natCast,he i p]

theorem lattice_all_card (j r : ℕ) :
    (A.goodResidues j).card * (r+1)^d ≤ (A.lattice j r).card := by
  let m := modulus j
  let u := m * (r+1)
  have hm : 0 < m := modulus_pos j
  have hr : radius j r = 8*d*u := by unfold u radius m; ring
  let W := ↥(A.goodResidues j) × (Fin d → Fin (r+1))
  let x (w : W) (i : Fin d) :=
    (if i = 0 then 4*d*u else 0) + m * (w.2 i).val + (w.1.val i).val
  have hb (w : W) (i : Fin d) :
      (if i = 0 then 4*d*u else 0) ≤ x w i ∧
      x w i ≤ (if i = 0 then 4*d*u else 0) + u := by
    have hh : m * ((w.2 i).val + 1) ≤ u := Nat.mul_le_mul_left _ (w.2 i).isLt
    rw [Nat.mul_add, Nat.mul_one] at hh
    have : (w.1.val i).val < m := (w.1.val i).isLt
    unfold x
    omega
  let g (w : W) (i : Fin d) : ↥(interval j r) :=
    ⟨(x w i : ℤ), Finset.mem_Icc.mpr (by
      have h₁ : 4*d*u + u ≤ radius j r := by
        rw [hr, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by have := d_ge; omega)
      have h₂ := hb w i
      split_ifs at h₂ <;> omega)⟩
  have hmem (w : W) : g w ∈ A.lattice j r := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn := cube_norm (u := (u : ℤ)) (by positivity) (fun i => (x w i : ℤ))
      (fun i => by split_ifs with h <;> have t := hb w i <;> simp only [h, ite_true,
        ite_false] at t ⊢ <;> exact_mod_cast t)
    have hr' : (radius j r : ℤ) = 8*d*(u:ℤ) := by exact_mod_cast hr
    obtain ⟨b,he⟩ := (Finset.mem_filter.mp w.1.prop).2
    refine ⟨hr'.symm ▸ hn.1, hr'.symm ▸ hn.2, b, ?_⟩
    intro p i
    have hdiv : p.val.val^j ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    change ((↑(x w i) : ℤ) : ZMod (p.val.val ^ j)) = _
    rw [← he p i, Int.cast_natCast, Int.cast_natCast]
    simp only [x, u, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero,
      hz, zero_mul, mul_zero, ite_self, zero_add]
  have hi : Function.Injective g := by
    intro v w hv
    have eq (i : Fin d) : m * (v.2 i).val + (v.1.val i).val =
        m * (w.2 i).val + (w.1.val i).val := by
      have ht : x v i = x w i := by
        exact_mod_cast (show (x v i : ℤ) = (x w i : ℤ) from congrArg Subtype.val (congrFun hv i))
      unfold x at ht
      omega
    have h₁ (i : Fin d) : (v.1.val i).val = (w.1.val i).val := by
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (v.1.val i).isLt,
        Nat.mod_eq_of_lt (w.1.val i).isLt, m] using congrArg (· % m) (eq i)
    refine Prod.ext (Subtype.ext (funext fun i => Fin.ext (h₁ i))) ?_
    funext i
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hm
    have ht := eq i
    rw [h₁ i] at ht
    exact Nat.add_right_cancel ht
  have h := Fintype.card_le_of_injective (fun w => (⟨g w, hmem w⟩ : ↥(A.lattice j r)))
    (fun _ _ eq => hi (congrArg Subtype.val eq))
  simpa [W,Fintype.card_fun] using h

theorem lattice_card (j r : ℕ) : (r+1)^d ≤ (A.lattice j r).card :=
  (Nat.le_mul_of_pos_left _ (A.goodResidues_pos j)).trans (A.lattice_all_card j r)

theorem lattice_pos (j r : ℕ) : 0 < (A.lattice j r).card :=
  lt_of_lt_of_le (by positivity) (A.lattice_card j r)

end System
end FiniteBorsuk.RealSharp
