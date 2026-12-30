module

public import FiniteBorsuk.FiniteDiameter
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Eight colors at the original diameter on finitely many real four-lines

We avoid every coordinate hyperplane simultaneously. The four-square
identity gives an explicit family of similarities, so it suffices to
avoid a finite union of proper hyperplanes in the parameter space.
For a finite subset its *own* diameter may be smaller than the original
one. The graph being colored here always tests original diameter pairs.
-/
@[expose] public noncomputable section
open scoped LinearAlgebra.Projectivization
namespace FiniteBorsuk.FiniteDiameter.Orthants

abbrev Four := Fin 4 → ℝ

private def rows (x : Four) : Fin 4 → Four :=
  ![![x 0, x 1, x 2, x 3],
    ![-x 1, x 0, -x 3, x 2],
    ![-x 2, x 3, x 0, -x 1],
    ![-x 3, -x 2, x 1, x 0]]

private def move (u x : Four) : Four := fun i => rows x i ⬝ᵥ u

private theorem same_norm (x : Four) (i : Fin 4) :
    rows x i ⬝ᵥ rows x i = x ⬝ᵥ x := by
  fin_cases i <;> simp [rows,dotProduct,Fin.sum_univ_four] <;> ring

private theorem conformal (u x y : Four) :
    move u x ⬝ᵥ move u y = (u ⬝ᵥ u) * (x ⬝ᵥ y) := by
  simp [move,rows,dotProduct,Fin.sum_univ_four]
  ring

private def functional (x : Four) (i : Fin 4) : Module.Dual ℝ Four where
  toFun := fun u => rows x i ⬝ᵥ u
  map_add' := fun _ _ => dotProduct_add _ _ _
  map_smul' := fun c y => dotProduct_smul c _ y

private theorem avoid {ι : Type*} [Finite ι] (x : ι → Four) (hx : ∀ i, x i ≠ 0) :
    ∃ u : Four, ∀ i j, move u (x i) j ≠ 0 := by
  let f := fun ij : ι × Fin 4 => functional (x ij.1) ij.2
  have hit (ij : ι × Fin 4) : ∃ y, f ij y ≠ 0 := by
    obtain ⟨i,j⟩ := ij
    refine ⟨rows (x i) j,?_⟩
    change rows (x i) j ⬝ᵥ rows (x i) j ≠ 0
    rw [same_norm]
    exact mt dotProduct_self_eq_zero.mp (hx i)
  obtain ⟨u,h⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hit
  exact ⟨u,fun i j => h (i,j)⟩

/-- Taking signs relative to the first coordinate does the orientation
and the sign comparison in one operation. -/
def signs (x : Four) : Fin 3 → Bool :=
  fun i => decide (0 < x 0 * x i.succ)

private theorem same_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : decide (0 < a) = decide (0 < b)) : 0 < a*b := by
  by_cases h : 0 < a
  · exact mul_pos h (of_decide_eq_true (e.symm.trans (decide_eq_true h)))
  have h' : ¬0 < b := fun u => h (of_decide_eq_true (e.trans (decide_eq_true u)))
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp h) ha)
    (lt_of_le_of_ne (not_lt.mp h') hb)

theorem signs_separate {x y : Four} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (e : signs x = signs y) : x ⬝ᵥ y ≠ 0 := by
  have h (i : Fin 4) : 0 < (x 0 * y 0) * (x i * y i) := by
    cases i using Fin.cases with
    | zero => exact mul_self_pos.mpr (mul_ne_zero (hx 0) (hy 0))
    | succ j =>
      rw [mul_mul_mul_comm]
      exact same_sign (mul_ne_zero (hx 0) (hx j.succ))
        (mul_ne_zero (hy 0) (hy j.succ)) (congrFun e j)
  have hp : 0 < (x 0*y 0)*(x ⬝ᵥ y) := by
    rw [dotProduct,Finset.mul_sum]
    exact Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
  exact right_ne_zero_of_mul hp.ne'

theorem eight_colors {ι : Type*} [Finite ι] (x : ι → Four) (hx : ∀ i, x i ≠ 0) :
    ∃ c : ι → Fin 8, ∀ i j, c i = c j → x i ⬝ᵥ x j ≠ 0 := by
  obtain ⟨u,h⟩ := avoid x hx
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq (by decide)
  refine ⟨fun i => e (signs (move u (x i))),fun i j he => ?_⟩
  have v := signs_separate (h i) (h j) (e.injective he)
  rw [conformal] at v
  exact right_ne_zero_of_mul v

def originalGraph (S : Set (ℙ ℝ Four)) : SimpleGraph S where
  Adj l m := l.val.rep ⬝ᵥ m.val.rep = 0
  symm := ⟨fun _ _ h => (dotProduct_comm _ _).trans h⟩
  loopless := ⟨fun l h => l.val.rep_nonzero (dotProduct_self_eq_zero.mp h)⟩

/-- Adjacency is independent of how the two lines are represented. -/
theorem originalGraph_adj {x y : Four} {hx : x ≠ 0} {hy : y ≠ 0}
    {S : Set (ℙ ℝ Four)} (i : Projectivization.mk ℝ x hx ∈ S)
    (j : Projectivization.mk ℝ y hy ∈ S) :
    (originalGraph S).Adj ⟨_,i⟩ ⟨_,j⟩ ↔ x ⬝ᵥ y = 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ x hx
  obtain ⟨b,hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ y hy
  change (Projectivization.mk ℝ x hx).rep ⬝ᵥ (Projectivization.mk ℝ y hy).rep = 0 ↔ _
  rw [← ha, ← hb]
  change ((a : ℝ) • x) ⬝ᵥ ((b : ℝ) • y) = 0 ↔ _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp [a.ne_zero,b.ne_zero]

theorem original_colorable {S : Set (ℙ ℝ Four)} (hs : S.Finite) :
    (originalGraph S).Colorable 8 := by
  let _ := hs.fintype
  obtain ⟨c,h⟩ := eight_colors (fun l : S => l.val.rep) (fun l => l.val.rep_nonzero)
  exact ⟨SimpleGraph.Coloring.mk c (fun {i j} he eq => h i j eq he)⟩

/-- Transport to any specific metric model at the stated diameter.
No pair in the chosen finite family needs to attain that diameter. -/
theorem original_cover {X : Type*} [MetricSpace X] {S : Set X} (hs : S.Finite)
    (x : S → Four) (hx : ∀ i, x i ≠ 0) {D : ℝ} (hd : 0 < D)
    (bound : ∀ i j : S, dist i.val j.val ≤ D)
    (edge : ∀ i j : S, dist i.val j.val = D → x i ⬝ᵥ x j = 0) :
    ∃ P : Fin 8 → Set X, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < D := by
  by_cases e : Metric.diam S < D
  · exact ⟨fun _ => S,Set.iUnion_const S,fun _ => e⟩
  have le : Metric.diam S ≤ D := Metric.diam_le_of_forall_dist_le hd.le
    (fun i hi j hj => bound ⟨i,hi⟩ ⟨j,hj⟩)
  have eq := le.antisymm (not_lt.mp e)
  let _ := hs.fintype
  obtain ⟨c,h⟩ := eight_colors x hx
  rw [← eq]
  apply (cover_iff hs (hd.trans_eq eq.symm)).mpr
  exact ⟨SimpleGraph.Coloring.mk c fun {i j} he same => h i j same
    (edge i j ((show dist i.val j.val = Metric.diam S from he).trans eq))⟩

end FiniteBorsuk.FiniteDiameter.Orthants
