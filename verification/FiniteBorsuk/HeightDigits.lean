module
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import FiniteBorsuk.HeightMeasure
public import Mathlib.Tactic.Ring

/-!
The finite probability spaces of the sixteen arithmetic refinements.
A child has coordinates b + J^i t, with the older digits on the right.
-/
@[expose] public noncomputable section
namespace FiniteBorsuk.Height

abbrev Tags (n : ℕ) := Fin 7 → Fin n

theorem tag_card (n : ℕ) : Fintype.card (Tags n) = n^7 := by
  simp [Tags]

def extend (J i : ℕ) : Tags (J^i) × Tags J ≃ Tags (J^(i+1)) := by
  refine (Equiv.prodComm _ _).trans ?_
  refine (Equiv.arrowProdEquivProdArrow (Fin 7) (fun _ => Fin J) (fun _ => Fin (J^i))).symm.trans ?_
  exact Equiv.piCongrRight (fun _ => finProdFinEquiv.trans (finCongr (pow_succ' J i).symm))

theorem extend_val (J i : ℕ) (u : Tags (J^i)) (v : Tags J) (k : Fin 7) :
    ((extend J i (u,v)) k).val = (u k).val + J^i * (v k).val := rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

theorem avg_le {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg,Finset.sum_add_distrib,add_div,avg,avg]

theorem avg_const [Nonempty ι] (x : ℝ) : avg (fun _ : ι => x) = x := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem avg_mul (a : ℝ) (f : ι → ℝ) : avg (fun i => a * f i) = a * avg f := by
  rw [avg,← Finset.mul_sum,mul_div_assoc,avg]

theorem avg_div (f : ι → ℝ) (a : ℝ) : avg (fun i => f i / a) = avg f / a := by
  rw [avg,← Finset.sum_div,div_right_comm,avg]

theorem avg_children {β : Type} [Fintype β] (e : ι × κ ≃ β) (f : β → ℝ) :
    avg (fun i => avg (fun j => f (e (i,j)))) = avg f := by
  unfold avg
  rw [← Finset.sum_div,← Fintype.sum_prod_type (fun p => f (e p)),Equiv.sum_comp e f,
    ← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end FiniteBorsuk.Height
