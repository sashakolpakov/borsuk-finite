module

public import FiniteBorsuk.MatrixShiftGram
public import FiniteBorsuk.MatrixNoiseLaw
public import FiniteBorsuk.MatrixShiftState
public import FiniteBorsuk.MatrixDoubleCount
public import FiniteBorsuk.MatrixMixture
public import FiniteBorsuk.MatrixRowRefresh

/-!
# Rectangular coordinates for a noisy split chart

The same row law and the same cost work at every precision, at every
positive modulus and for every choice of the two designated rows.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Split.Layout

open Pivot Pivot.Mesh
attribute [local instance] stateMetric stateMeas baseMetric baseMeas

variable {k b ℓ n : ℕ} [NeZero n] (D : Layout k ℓ b) (A : Domain k ℓ)

def price (A : Domain k ℓ) (b : ℕ) : ℝ := (Shift.cost k b : ℝ) * A.rowCost

theorem price_nonneg (b : ℕ) : 0 ≤ price A b :=
  mul_nonneg (Nat.cast_nonneg _) A.rowCost_nonneg

def NoisyLaw (j : ℕ) : Prop :=
  MeasurePreserving (fun p : PairBase k b ℓ × Mesh.Space k ℓ =>
    put p.2 (D.noisy j p.1.1 p.1.2))
    ((pairLaw k b ℓ).prod (Gauss.uniform A.region))
    ((coding A).level j : Measure (State k ℓ))

theorem sample_domination {j : ℕ} (h : D.NoisyLaw A j) (r : Fin k) :
    ((coding A).level j : Measure (State k ℓ)) ≤
      ENNReal.ofReal (price A b) •
        (source (auxiliary k b ℓ : Measure (Auxiliary k b ℓ))
          (rowLaw ℓ : Measure (Row ℓ)) (Columns (b+b) k n)).map (D.sample j r) := by
  refine mixture_domination (pairLaw k b ℓ) (cubeLaw k ℓ : Measure (Mesh.Space k ℓ))
    (rowLaw ℓ : Measure (Row ℓ)) Shift.good Shift.good_card
    (D.sample j r) (D.sample_measurable j r) (c := A.rowCost) ?_
  intro i hi
  have he : (fun p : PairBase k b ℓ × Mesh.Space k ℓ × Row ℓ =>
      D.sample j r ((p.1,p.2.1),i,p.2.2)) =
      (fun p => put (refresh r p.2) (D.noisy j (p.1.1 * Shift.move i) p.1.2)) := by
    funext p
    exact D.sample_good j r (p.1,p.2.1) i hi p.2.2
  rw [he]
  unfold NoisyLaw at h
  exact dominated_prod_map h (shiftFirst_preserving i) (refresh_measurable ℓ r)
    (A.row_domination r)

def rectangle {j : ℕ} (h : D.NoisyLaw A j) (n : ℕ) [NeZero n] (r s : Fin k) :
    Rectangle k ℓ (b+b) n (rowBox ℓ) (rowLaw ℓ : Measure (Row ℓ)) (price A b)
      ((coding A).level j) r s where
  S := Auxiliary k b ℓ
  α := auxiliary k b ℓ
  left := D.sample j r
  right := D.sample j s
  ml := D.sample_measurable j r
  mr := D.sample_measurable j s
  dl := D.sample_domination A h r
  dr := D.sample_domination A h s
  X a := clipMatrix a.2
  Y a := clipMatrix a.2
  rowLeft := D.sample_row j r
  rowRight := D.sample_row j s
  H := Shift.J b n
  unit := Shift.J_unit b n
  P a := Shift.P D a.1.1 (residual j n a.1.2)
  Q a := Shift.P D a.1.1 (residual j n a.1.2)
  L a c := Shift.L D a.1.1 c.1.1 (residual j n a.1.2) (residual j n c.1.2)
  R a c := Shift.R D a.1.1 c.1.1 (residual j n a.1.2) (residual j n c.1.2)
  gram := by
    intro a c i i' x y _ _
    simp only [residueGram, gramAt, readAt, sample_reduce]
    exact Shift.gram D a.1.1 c.1.1 _ _ i i'

theorem rectangles_of_law (h : ∀ j, D.NoisyLaw A j) :
    Rectangles A (ℓ-2*k) (rowBox ℓ) (rowLaw ℓ) (price A b) := by
  have hc : ℓ = k+b+(k+b) := by
    simpa [Both,Half] using Fintype.card_congr D.col
  rw [show ℓ-2*k = b+b by omega]
  exact fun j n _ r s => ⟨D.rectangle A (h j) n r s⟩

theorem rectangles (hA : A.residues = D.residues) :
    Rectangles A (ℓ-2*k) (rowBox ℓ) (rowLaw ℓ) (price A b) :=
  D.rectangles_of_law A (fun j => D.level_noise hA j)

end FiniteBorsuk.MatrixModel.Split.Layout
