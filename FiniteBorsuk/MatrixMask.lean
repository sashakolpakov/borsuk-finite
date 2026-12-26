module

public import FiniteBorsuk.MatrixSlices
public import FiniteBorsuk.RealArcs

/-!
# Product of the disjoint scalar arc masks for the matrix problem
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer

namespace FiniteBorsuk.MatrixModel.Pivot

variable {h : ℕ}

def points (N : ℕ) (z : Spectrum h) (i : Fin h) : ℝ :=
  Arc.point N (z.1 i).val (z.2 i)

def mask (N : ℕ) (z : Spectrum h) : ℝ :=
  ∏ i, Arc.mask N (z.1 i).val (z.2 i)

theorem mask_eventually_one (z : Spectrum h) :
    ∀ᶠ N : ℕ in atTop, mask N z = 1 := by
  have hm : ∀ᶠ N : ℕ in atTop, ∀ i, Arc.mask N (z.1 i).val (z.2 i) = 1 :=
    eventually_all.mpr fun _ => Arc.mask_eventually_one _ _
  exact hm.mono fun _ h => Finset.prod_eq_one fun i _ => h i

theorem mask_tendsto (z : Spectrum h) :
    Tendsto (fun N => mask N z) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((mask_eventually_one z).mono fun _ he => he.symm)

theorem mask_one {N : ℕ} {z : Spectrum h} (hm : mask N z ≠ 0) :
    mask N z = 1 ∧ ∀ i, points N z i ∈ Arc.arc N (z.1 i).val := by
  have hc (i : Fin h) : points N z i ∈ Arc.cell N (z.1 i).val := by
    by_contra hi
    exact hm (Finset.prod_eq_zero (Finset.mem_univ i)
      (show Arc.mask N (z.1 i).val (z.2 i) = 0 from ite_eq_right hi))
  exact ⟨Finset.prod_eq_one (fun i _ => ite_eq_left (hc i)), fun i => Arc.cell_subset _ _ (hc i)⟩

theorem points_measurable (N : ℕ) : Measurable (points (h := h) N) := by
  refine Measurable.of_eval fun i => ?_
  have hc : Measurable (fun x : Frequency h => ((x i).val : ℝ)) := measurable_of_countable _
  exact (hc.comp measurable_fst).add (((measurable_pi_apply i).comp measurable_snd).div_const _)

theorem mask_measurable (N : ℕ) : Measurable (mask (h := h) N) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  exact measurable_from_prod_countable_right (fun r => (Arc.mask_measurable N (r i).val).comp
    (measurable_pi_apply i))

end FiniteBorsuk.MatrixModel.Pivot
