module

public import FiniteBorsuk.RealSharpTail
public import FiniteBorsuk.RealSharpSieve
public import FiniteBorsuk.RealSharpLists

/-! # Applying the primitive sieve to the marked grids -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension] (A : System d)
attribute [local instance] primeFact boolMetric ambientMetric ambientMeas

theorem vector_injective (j r : ℕ) : Function.Injective (A.lists.vector j r) := by
  intro i k eq
  apply (A.grid j r).injective
  exact funext fun l => Subtype.ext (congrFun eq l)

theorem points_admissible {j r : ℕ} {x : IV d} (hx : x ∈ points A.lists j r) :
    A.admissible j x := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp (A.indexEquiv j r i).prop).2.2.2

theorem points_nonzero {j r : ℕ} {x : IV d} (hx : x ∈ points A.lists j r) :
    x ≠ 0 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact A.nonzero j r i

theorem points_bounds {j r : ℕ} {x : IV d} (hx : x ∈ points A.lists j r)
    (i : Fin d) : (x i).natAbs ≤ radius j r := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (A.grid j r k i).prop
  change (A.grid j r k i).val.natAbs ≤ _
  omega

theorem points_loss (ε : ℝ) (he : 0 < ε) :
    ∃ J, ∀ j ≥ J, ∃ N, ∀ r ≥ N,
      ((points A.lists j r).card : ℝ) - (primitive (points A.lists j r)).card <
        ε * (points A.lists j r).card := by
  let C : ℝ := 2 * (3 * (↑(8*d : ℕ) : ℝ))^d
  obtain ⟨J,hJ⟩ := exists_nat_gt (C / ε)
  refine ⟨J+1,fun j hj => ⟨(modulus j)^d*j,fun r hr => ?_⟩⟩
  have hj' : 0 < j := by omega
  have hC : C / (j : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hj'),mul_comm,← div_lt_iff₀ he]
    exact hJ.trans_le (Nat.cast_le.mpr (by omega))
  have hs : (A.goodResidues j).card * (r+1)^d ≤ (points A.lists j r).card := by
    rw [points_card _ _ _ (A.vector_injective j r)]
    change _ ≤ (A.lattice j r).card - 1 + 1
    rw [Nat.sub_add_cancel (A.lattice_pos j r)]
    exact A.lattice_all_card j r
  exact (A.loss_bound hj' (hr.trans (Nat.le_succ r)) hs
    (fun _ hx => A.points_bounds hx) (fun _ hx => A.points_nonzero hx)
    (fun _ hx => A.points_admissible hx)).trans_lt
      (mul_lt_mul_of_pos_right hC (Nat.cast_pos.mpr (points_pos _ _ _)))

theorem upper {B T D : Type*} [MeasurableSpace T] [TopologicalSpace B]
    [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D] {a : ℝ}
    (H : Inputs A.lists (fun x y => dot x y ≠ 0) a T B D) (ha : 0 ≤ a) :
    sInf (ratios d) ≤ a :=
  upper_from_inputs A.lists H ha A.vector_injective A.nonzero
    ⟨2,fun _ hj _ _ hx _ hy =>
      A.admissible_sign hj (A.points_admissible hx) (A.points_admissible hy)⟩ A.points_loss

end FiniteBorsuk.RealSharp.System
