module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Counting congruence solutions on a split matrix chart

Fixing W makes the equation additive in the pair (Z,T). We count its
kernel together with the reduction constraints on Z and T, then sum over
all admissible W. Only the orders of the target groups enter the bound,
so it works unchanged over composite rings and in even characteristic.
-/

@[expose] public noncomputable section

open Matrix Finset

namespace FiniteBorsuk.MatrixModel.Split

abbrev Block (k b n : ℕ) := Matrix (Fin k) (Fin b) (ZMod n)

/-- The variables are ordered as ((Z,T),W) to group the additive fiber. -/
abbrev Triple (k b n : ℕ) := (Block k b n × Block k k n) × Block k b n

variable {k b n m h : ℕ}

def cross (Z W : Block k b n) (T : Block k k n) : Block k k n :=
  T - Tᵀ - (4 : ZMod n) • (Z * Wᵀ)

def reduce (d : m ∣ n) (X : Block k b n) : Block k b m :=
  X.map (ZMod.castHom d (ZMod m))

@[simp] theorem reduce_apply (d : m ∣ n) (X : Block k b n) (i j) :
    reduce d X i j = ZMod.castHom d (ZMod m) (X i j) := rfl

private def reduction (d : m ∣ n) : Block k b n →+ Block k b m where
  toFun := reduce d
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp only [reduce_apply, Matrix.add_apply, map_add]

private theorem cross_add (W Z Z' : Block k b n) (T T' : Block k k n) :
    cross (Z + Z') W (T + T') = cross Z W T + cross Z' W T' := by
  simp only [cross, Matrix.transpose_add, Matrix.add_mul, smul_add]
  abel

private def test (d : m ∣ n) (L : Block k k n →+ (Fin h → ZMod n)) (W : Block k b n) :
    (Block k b n × Block k k n) →+ ((Fin h → ZMod n) × Block k b m × Block k k m) where
  toFun p := (L ((2 : ZMod n) • cross p.1 W p.2), reduction d p.1, reduction d p.2)
  map_zero' := by simp [cross]
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, cross_add, smul_add, map_add, Prod.mk_add_mk]

variable [NeZero n]

def configs (b : ℕ) (d : m ∣ n) (L : Block k k n →+ (Fin h → ZMod n)) :
    Finset (Triple k b n) :=
  univ.filter fun p => L ((2 : ZMod n) • cross p.1.1 p.2 p.1.2) = 0 ∧
    reduce d p.1.1 = 0 ∧ reduce d p.2 = 0 ∧ reduce d p.1.2 = 0

@[simp] theorem mem_configs {d : m ∣ n} {L : Block k k n →+ (Fin h → ZMod n)}
    {p : Triple k b n} :
    p ∈ configs b d L ↔ L ((2 : ZMod n) • cross p.1.1 p.2 p.1.2) = 0 ∧
      reduce d p.1.1 = 0 ∧ reduce d p.2 = 0 ∧ reduce d p.1.2 = 0 := by
  simp [configs]

theorem card_block (k b n : ℕ) [NeZero n] :
    Fintype.card (Block k b n) = n^(k*b) := by
  change Fintype.card (Fin k → Fin b → ZMod n) = _
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm b k]

private theorem kernel_count {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) :
    Fintype.card G ≤ (univ.filter fun x => f x = 0).card * Fintype.card H := by
  classical
  have hc := AddSubgroup.card_ker_mul_card_range f
  have hr : Nat.card f.range ≤ Nat.card H :=
    Nat.card_le_card_of_injective (fun a : f.range => a.val) Subtype.val_injective
  have h := hc.symm.trans_le (Nat.mul_le_mul_left _ hr)
  change Nat.card G ≤ Nat.card {x : G // f x = 0} * Nat.card H at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- The relative mass of the good triples is at least
1 / (n^h m^(2kb+k²)), without a surjectivity hypothesis on L. -/
theorem split_count [NeZero m] (b : ℕ) (d : m ∣ n)
    (L : Block k k n →+ (Fin h → ZMod n)) :
    Fintype.card (Triple k b n) ≤ (configs b d L).card * n^h * m^(2*k*b+k*k) := by
  let small : Finset (Block k b n) := univ.filter fun W => reduce d W = 0
  let fiber (W : Block k b n) := univ.filter fun p => test d L W p = 0
  have hw : Fintype.card (Block k b n) ≤ small.card * m^(k*b) := by
    rw [← card_block k b m]
    exact kernel_count (reduction d)
  have hp (W : Block k b n) : Fintype.card (Block k b n × Block k k n) ≤
      (fiber W).card * (n^h * (m^(k*b) * m^(k*k))) := by
    have hc : Fintype.card ((Fin h → ZMod n) × Block k b m × Block k k m) =
        n^h * (m^(k*b) * m^(k*k)) := by
      rw [Fintype.card_prod, Fintype.card_prod, card_block, card_block,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← hc]
    exact kernel_count (test d L W)
  have hs : (configs b d L).card = ∑ W ∈ small, (fiber W).card := by
    unfold configs small
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ => ?_
    by_cases hW : reduce d W = 0
    · rw [ite_eq_left hW]
      unfold fiber
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [test, reduction, hW]
    · simp [hW]
  calc
    Fintype.card (Triple k b n) =
        Fintype.card (Block k b n × Block k k n) * Fintype.card (Block k b n) :=
      Fintype.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = (∑ _ ∈ small, Fintype.card (Block k b n × Block k k n)) * m^(k*b) := by
      rw [sum_const, smul_eq_mul]
      ring
    _ ≤ (∑ W ∈ small, (fiber W).card * (n^h * (m^(k*b) * m^(k*k)))) * m^(k*b) :=
      Nat.mul_le_mul_right _ (Finset.sum_le_sum fun W _ => hp W)
    _ = (configs b d L).card * n^h * m^(2*k*b+k*k) := by
      rw [← Finset.sum_mul, ← hs, show 2*k*b+k*k = k*b+k*b+k*k by ring, pow_add, pow_add]
      ring

end FiniteBorsuk.MatrixModel.Split
