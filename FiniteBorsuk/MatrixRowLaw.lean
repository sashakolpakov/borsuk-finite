module

public import FiniteBorsuk.MatrixState
public import FiniteBorsuk.MatrixWeights
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Replacing one row of a uniform random matrix

Swapping a specified row with an independent uniform row permutes the
coordinates of the product cube. Its first marginal is again the original
cube law. The cost of restriction to the grid domain is therefore one
volume ratio, independent of the row or the arithmetic precision.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ : ℕ}

def cubeSet (ι : Type) : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1

theorem cubeSet_measurable (ι : Type) [Fintype ι] : MeasurableSet (cubeSet ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem cubeSet_volume (ι : Type) [Fintype ι] : volume (cubeSet ι) = 2 ^ Fintype.card ι := by
  rw [cubeSet, volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, one_add_one_eq_two, ENNReal.ofReal_ofNat,
    Finset.prod_const, Finset.card_univ]

def rowBox (ℓ : ℕ) : Set (Row ℓ) := WithLp.ofLp ⁻¹' cubeSet (Fin ℓ)

theorem rowBox_measurable (ℓ : ℕ) : MeasurableSet (rowBox ℓ) :=
  (PiLp.volume_preserving_ofLp (Fin ℓ)).measurable (cubeSet_measurable _)

theorem rowBox_volume (ℓ : ℕ) : volume (rowBox ℓ) = 2 ^ ℓ := by
  rw [rowBox, (PiLp.volume_preserving_ofLp (Fin ℓ)).measure_preimage
    (cubeSet_measurable _).nullMeasurableSet, cubeSet_volume, Fintype.card_fin]

theorem rowBox_pos (ℓ : ℕ) : volume (rowBox ℓ) ≠ 0 := by
  rw [rowBox_volume]
  positivity

theorem rowBox_finite (ℓ : ℕ) : volume (rowBox ℓ) ≠ ⊤ := by
  rw [rowBox_volume]
  finiteness

def rowLaw (ℓ : ℕ) : ProbabilityMeasure (Row ℓ) :=
  ⟨(volume (rowBox ℓ))⁻¹ • volume.restrict (rowBox ℓ), ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (rowBox_pos _) (rowBox_finite _)]⟩⟩

theorem rowLaw_eq (ℓ : ℕ) : (rowLaw ℓ : Measure (Row ℓ)) =
    (volume (rowBox ℓ))⁻¹ • volume.restrict (rowBox ℓ) := rfl

def cubeLaw (k ℓ : ℕ) : ProbabilityMeasure (Space k ℓ) :=
  ⟨Gauss.uniform (cubeSet (Axis k ℓ)), ⟨by
    rw [Gauss.uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      cubeSet_volume, ENNReal.inv_mul_cancel (by positivity) (by finiteness)]⟩⟩

theorem cubeLaw_eq (k ℓ : ℕ) : (cubeLaw k ℓ : Measure (Space k ℓ)) =
    Gauss.uniform (cubeSet (Axis k ℓ)) := rfl

def rowClip (x : ℝ) : ℝ := (Set.projIcc (-1) 1 (by norm_num) x).val

private theorem clip_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : rowClip x = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hx)

def clipMatrix (X : Space k ℓ) : Mat k ℓ :=
  Matrix.of fun i j => rowClip (X (i,j))

def refresh (r : Fin k) (p : Space k ℓ × Row ℓ) : Space k ℓ :=
  fun a => rowClip (if a.1 = r then p.2 a.2 else p.1 a)

theorem refresh_measurable (ℓ : ℕ) (r : Fin k) :
    Measurable (refresh (ℓ := ℓ) r) := by
  have hc : Continuous rowClip := continuous_subtype_val.comp continuous_projIcc
  apply Continuous.measurable
  apply continuous_pi
  intro a
  simp only [refresh]
  apply hc.comp
  by_cases ha : a.1 = r <;> simp only [ha, ↓reduceIte] <;> fun_prop

theorem refresh_bound (r : Fin k) (p : Space k ℓ × Row ℓ) (i : Axis k ℓ) :
    |refresh r p i| ≤ 1 :=
  abs_le.mpr (Set.projIcc (-1 : ℝ) 1 (by norm_num)
    (if i.1 = r then p.2 i.2 else p.1 i)).prop

theorem refresh_matrix (r : Fin k) (X : Space k ℓ) (x : Row ℓ) (hx : x ∈ rowBox ℓ) :
    Coding.matrix (refresh r (X,x)) = replaceRow (clipMatrix X) r x := by
  ext i j
  have hxj : x j ∈ Set.Icc (-1 : ℝ) 1 := hx j (Set.mem_univ _)
  by_cases hi : i = r <;>
    simp [Coding.matrix, refresh, clipMatrix, replaceRow, hi, clip_eq hxj]

def Domain.rowCost (A : Domain k ℓ) : ℝ :=
  ((volume A.region)⁻¹ * volume (cubeSet (Axis k ℓ))).toReal

theorem Domain.rowCost_nonneg (A : Domain k ℓ) : 0 ≤ A.rowCost := ENNReal.toReal_nonneg

end FiniteBorsuk.MatrixModel.Pivot.Mesh
