module

public import FiniteBorsuk.MatrixDoubles
public import FiniteBorsuk.MatrixMajor

/-!
# Uniform cost of the double increments

An arbitrary increment is the sum of a good one and a matrix of bits.
This works unchanged at modulus one or any even modulus.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Shift

open Pivot MeasureTheory
open scoped ENNReal Classical

variable {k b n : ℕ} [NeZero n]

def cost (k b : ℕ) : ℕ := 2 ^ (k * (b+b))

theorem cost_pos (k b : ℕ) : 0 < cost k b := by unfold cost; positivity

theorem good_card :
    Fintype.card (Columns (b+b) k n) ≤
      cost k b * Fintype.card {i : Columns (b+b) k n // good i} := by
  let F := Columns (b+b) k n
  let B := Fin (b+b) → Fin k → Fin 2
  let add : B × {i : F // good i} → F := fun z a c =>
    ((z.1 a c).val : ZMod n) + z.2.val a c
  have hs : Function.Surjective add := by
    intro i
    let j : F := fun a c => (((i a c).val / 2 : ℕ) : ZMod n)
    let r : B := fun a c => ⟨(i a c).val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨(r, ⟨fun a c => 2 * j a c, j, fun _ _ => rfl⟩), ?_⟩
    funext a c
    have he := congrArg (fun v : ℕ => (v : ZMod n)) (Nat.mod_add_div (i a c).val 2)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using he
  have hB : Fintype.card B = cost k b := by
    simp only [B, Fintype.card_fun, Fintype.card_fin, cost, ← pow_mul]
  simpa only [Fintype.card_prod, hB] using Fintype.card_le_of_surjective add hs

end FiniteBorsuk.MatrixModel.Split.Shift
