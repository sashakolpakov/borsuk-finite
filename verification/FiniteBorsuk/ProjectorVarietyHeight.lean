import FiniteBorsuk.ProjectorVarietyRational
import PointCount.Projector
import PointCount.Paper

/-!
# The projective description of the actual sieve

The Euclidean length of a primitive integer representative is a
well-defined height of a rational projective line. The matrix obtained
from that line is exactly the explicit matrix in the finite count.
-/
noncomputable section
open PointCount Configuration
open scoped LinearAlgebra.Projectivization
namespace FiniteBorsuk.ProjectorVariety
attribute [local instance] Sieve.vectorEq

private theorem dot_eq (x y : Vector9) :
    dot x y = ∑ i, x i*y i := by
  rw [dot, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem integer_entry (x : Vector9) (i j : Fin 9) :
    projector (rationalVector x) i j = Projector.P x i j := by
  rw [Projector.entry,entry,Q,dotProduct,dot_eq]
  simp only [rationalVector,Int.cast_sum,Int.cast_mul]

theorem line_matrix (x : Vector9) (hx : x ≠ 0) :
    (rationalLines.symm (integerLine x hx)).val = Matrix.of (Projector.P x) := by
  have e : rationalLines (ofVector _ (rational_nonisotropic (cast_ne hx))) = integerLine x hx :=
    line_ofVector _ _
  rw [← e,Equiv.symm_apply_apply]
  ext i j
  exact integer_entry x i j

theorem same_iff {x y : Vector9} (hx : x ≠ 0) (hy : y ≠ 0) :
    integerLine x hx = integerLine y hy ↔ SameLine x y := by
  rw [← Projector.eq_iff_sameLine hx hy]
  constructor
  · intro e
    have v := congrArg (fun l => (rationalLines.symm l).val) e
    change (rationalLines.symm (integerLine x hx)).val =
      (rationalLines.symm (integerLine y hy)).val at v
    rw [line_matrix,line_matrix] at v
    exact v
  intro h
  apply rationalLines.symm.injective
  apply Subtype.ext
  rw [line_matrix,line_matrix,h]

theorem primitive_representative (l : ℙ ℚ (V ℚ)) :
    ∃ (x : Vector9) (hx : x ≠ 0), Sieve.Primitive x ∧ integerLine x hx = l := by
  obtain ⟨x,hx,he⟩ := integral_representative l
  have hc : Sieve.content x ≠ 0 := by
    intro e
    apply hx
    funext i
    have h := Sieve.content_dvd x i
    rw [e,Nat.cast_zero,zero_dvd_iff] at h
    exact h
  choose y hy using Sieve.content_dvd x
  have eq : x = (fun i => (Sieve.content x:ℤ) * y i) := funext hy
  have hn : y ≠ 0 := by
    intro h
    apply hx
    exact eq.trans (by simp [h,funext_iff])
  have hprim := congrArg Sieve.content eq
  rw [Sieve.content_scale,Int.natAbs_natCast] at hprim
  have p : Sieve.content y = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) (hprim.symm.trans (Nat.mul_one _).symm)
  exact ⟨y,hn,p,(line_scale hx hn (fun i => (hy i).symm)).symm.trans he⟩

def height (l : ℙ ℚ (V ℚ)) : ℝ := length (primitive_representative l).choose

theorem height_eq {x : Vector9} (hx : x ≠ 0) (hp : Sieve.Primitive x) :
    height (integerLine x hx) = length x := by
  let l := integerLine x hx
  let z := (primitive_representative l).choose
  obtain ⟨hz,hz',e⟩ : ∃ hz : z ≠ 0, Sieve.Primitive z ∧ integerLine z hz = l :=
    (primitive_representative l).choose_spec
  have u := Sieve.primitive_same_line hz' hp ((same_iff hz hx).mp e)
  change length z = length x
  exact u.elim (congrArg length) (fun h => (congrArg length h).trans (neg_length x))

theorem height_squared {x : Vector9} (hx : x ≠ 0) (hp : Sieve.Primitive x) :
    height (integerLine x hx)^2 = (dot x x : ℝ) := by
  rw [height_eq hx hp,length,Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _),dot_eq,Int.cast_sum]
  simp only [Int.cast_mul]

/-- There is exactly one integer vector of the published list over each
of the selected projective points. -/
def selected : {x : Vector9 // x ∈ Paper.A} ↪ ℙ ℚ (V ℚ) where
  toFun x := integerLine x.val (Paper.nonzero x.val x.property)
  inj' x y e := by
    apply Subtype.ext
    by_contra ne
    exact Paper.distinct _ x.property _ y.property ne
      ((same_iff (Paper.nonzero _ x.property) (Paper.nonzero _ y.property)).mp e)

theorem selected_height (x : {x : Vector9 // x ∈ Paper.A}) :
    height (selected x)^2 = (dot x.val x.val : ℝ) :=
  height_squared (Paper.nonzero _ x.property) (Sieve.mem_universe.mp x.property).1

end FiniteBorsuk.ProjectorVariety
