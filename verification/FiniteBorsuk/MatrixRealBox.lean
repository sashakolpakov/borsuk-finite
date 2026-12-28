module

public import FiniteBorsuk.MatrixHeatRows
import FiniteBorsuk.MatrixNormalDensity

/-!
# The Gaussian domain in grid coordinates

The grid indexes coordinates by pairs. Listing the entries in this
order preserves the product Gaussian law, compactness and the two
row inequalities. In particular the zero matrix is excluded when
both dimensions are positive.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace FiniteBorsuk.MatrixModel.Gauss

def realBox (k ℓ : ℕ) : Set (Fin k × Fin ℓ → ℝ) :=
  {x | Matrix.of (fun i a => x (i,a)) ∈ rowDomain k ℓ}

private def flatten (k ℓ : ℕ) (x : Mat k ℓ) (i : Fin k × Fin ℓ) : ℝ := x i.1 i.2

theorem realBox_compact (k ℓ : ℕ) : IsCompact (realBox k ℓ) := by
  have hc : Continuous (flatten k ℓ) :=
    continuous_pi fun i => continuous_id.matrix_elem i.1 i.2
  have he : realBox k ℓ = flatten k ℓ '' rowDomain k ℓ := by
    ext x
    exact ⟨fun h => ⟨Matrix.of (fun i a => x (i,a)),h,rfl⟩,
      by rintro ⟨y,hy,rfl⟩; exact hy⟩
  rw [he]
  exact (compact_rowDomain k ℓ).image hc

theorem realBox_mass_eq (k ℓ : ℕ) :
    (iid (Fin k × Fin ℓ)).real (realBox k ℓ) = (standard k ℓ).real (rowDomain k ℓ) := by
  have hm : MeasurePreserving (flatten k ℓ) (standard k ℓ) (iid (Fin k × Fin ℓ)) :=
    flatten_law (gaussianReal 0 1)
  rw [measureReal_def,← hm.map_eq,Measure.map_apply hm.measurable
    (realBox_compact k ℓ).measurableSet]
  rfl

theorem realBox_mass (k ℓ : ℕ) (hk : 0 < k) (hℓ : 256 * k ≤ ℓ) :
    1/2 ≤ (iid (Fin k × Fin ℓ)).real (realBox k ℓ) := by
  rw [realBox_mass_eq]
  exact rowDomain_mass k ℓ hk hℓ

theorem realBox_rows (k ℓ : ℕ) (x : Fin k × Fin ℓ → ℝ) (hx : x ∈ realBox k ℓ) :
    RowBound (Matrix.of fun i a => x (i,a)) := hx.1

theorem realBox_rank (k ℓ : ℕ) (hℓ : 0 < ℓ) (x : Fin k × Fin ℓ → ℝ)
    (hx : x ∈ realBox k ℓ) : (Matrix.of fun i a => x (i,a)).rank = k :=
  hx.2.rank hℓ

theorem realBox_nonzero (k ℓ : ℕ) (hk : 0 < k) (hℓ : 0 < ℓ) : 0 ∉ realBox k ℓ := by
  intro h
  have he : (0 : Mat k ℓ).rank = k := realBox_rank k ℓ hℓ 0 h
  rw [Matrix.rank_zero] at he
  exact hk.ne he

theorem realBox_bound (k ℓ : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ realBox k ℓ, ∀ i, |x i| ≤ R := by
  obtain ⟨C,hC⟩ := (realBox_compact k ℓ).exists_bound_of_continuousOn continuousOn_id
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans ((hC x hx).trans (le_max_right _ _))

end FiniteBorsuk.MatrixModel.Gauss
