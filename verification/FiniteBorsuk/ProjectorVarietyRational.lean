module

public import FiniteBorsuk.ProjectorVarietyDensity
public import Mathlib.Analysis.Real.Sqrt

/-!
# Integer representatives of rational lines

Clearing a common denominator gives an integral representative, without
choosing a scale on projective space. The sign does not affect length.
-/
@[expose] public noncomputable section
namespace FiniteBorsuk.ProjectorVariety
open scoped LinearAlgebra.Projectivization

def rationalVector (x : V ℤ) : V ℚ := fun i => (x i : ℚ)

theorem cast_ne {x : V ℤ} (h : x ≠ 0) : rationalVector x ≠ 0 := by
  intro e
  exact h (funext fun i => Int.cast_eq_zero.mp (congrFun e i : (x i : ℚ) = 0))

def integerLine (x : V ℤ) (hx : x ≠ 0) : ℙ ℚ (V ℚ) :=
  Projectivization.mk ℚ (rationalVector x) (cast_ne hx)

theorem integral_representative (l : ℙ ℚ (V ℚ)) :
    ∃ (x : V ℤ) (hx : x ≠ 0), integerLine x hx = l := by
  let D := ∏ i, (l.rep i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (l.rep i).den_ne_zero
  have lift (i) : ∃ z : ℤ, (z:ℚ) = (D:ℚ)*l.rep i := by
    have hd : (l.rep i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (l.rep j).den) (Finset.mem_univ i)
    obtain ⟨d,e⟩ := hd
    have hu : ((l.rep i).den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (l.rep i).den_ne_zero
    have he := (div_eq_iff hu).mp (Rat.num_div_den (l.rep i))
    refine ⟨(l.rep i).num*(d:ℤ),?_⟩
    rw [e,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,he]
    ring
  choose x hx using lift
  have e : (D:ℚ) • l.rep = rationalVector x := funext fun i => (hx i).symm
  have hn : x ≠ 0 := by
    intro hx'
    have z : (D:ℚ) • l.rep = 0 := e.trans (by simp [hx',rationalVector,funext_iff])
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hD) l.rep_nonzero z
  exact ⟨x,hn,((Projectivization.mk_eq_mk_iff' ℚ _ _ (cast_ne hn) l.rep_nonzero).mpr
    ⟨D,e⟩).trans l.mk_rep⟩

theorem line_scale {x y : V ℤ} (hx : x ≠ 0) (hy : y ≠ 0) {a : ℤ}
    (h : ∀ i, a*y i = x i) : integerLine x hx = integerLine y hy := by
  apply (Projectivization.mk_eq_mk_iff' ℚ _ _ (cast_ne hx) (cast_ne hy)).mpr
  refine ⟨(a:ℚ),funext fun i => ?_⟩
  exact (Int.cast_mul a (y i)).symm.trans (congrArg (fun z : ℤ => (z:ℚ)) (h i))

def length (x : V ℤ) : ℝ := Real.sqrt (∑ i, (x i:ℝ) * (x i:ℝ))

theorem neg_length (x : V ℤ) : length (fun i => -x i) = length x := by
  simp [length]

end FiniteBorsuk.ProjectorVariety
