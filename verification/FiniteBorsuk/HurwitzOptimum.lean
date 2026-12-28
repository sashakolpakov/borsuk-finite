import FiniteBorsuk.HurwitzCap
import FiniteBorsuk.HurwitzEquality
import FiniteBorsuk.HurwitzOpenCap

/-! # The numerical value of the independence threshold in order five -/

namespace FiniteBorsuk.Hurwitz

open FiniteBorsuk.Hurwitz.Lattice

/-- The upper estimate is attained on a measurable independent cap. -/
theorem measurable_optimum : sSup measurableMasses = 5 / 256 := by
  obtain ⟨K,hK,hi,hk⟩ := Frame.open_cap (Frame.axis 0)
  have hm : angular.real K ∈ measurableMasses := ⟨K,hK,hi,rfl⟩
  have hb : (5:ℝ)/256 ∈ upperBounds measurableMasses := by
    rintro r ⟨F,hF,hind,rfl⟩
    exact Frame.measurable_cap (α := 5/256) Frame.projective_cap F hF hind
  exact le_antisymm (csSup_le ⟨_,hm⟩ hb) (hk.trans (le_csSup ⟨_,hb⟩ hm))

/-- The infimum over finite sets of distinct nonzero integral vectors.
Different vectors are allowed to span the same right line. -/
theorem integral_optimum : sInf integralRatios = 5 / 256 :=
  measurable_transfer.trans measurable_optimum

theorem compact_optimum : sSup compactMasses = 5 / 256 :=
  sharp_transfer.symm.trans integral_optimum

end FiniteBorsuk.Hurwitz
