module

public import FiniteBorsuk.MatrixPresentation
public import FiniteBorsuk.MatrixIndependent

/-!
# Korsky's block map and the span of the integral generators

The spectral estimate can be stated directly for the image of the map
X ↦ ⨁ᵢ ∑ v ∈ Wᵢ, Uᵥ X Uᵥᵀ from Section 3 of Korsky's paper.
-/

@[expose] public noncomputable section

open Matrix Finset Real
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Signed

variable {q u t : ℕ} (hq : 2^u = q+1) (B : BinaryForm u t)

abbrev Input (u t : ℕ) := Matrix (GroupWord u t) (GroupWord u t) ℝ

/-- The signed translation by v for a binary bilinear form. -/
def translation (v : GroupWord u t) : Input u t :=
  Matrix.of fun x a => atom (signOf B) v a x

/-- Direct sum in the ordering given by rowIndex. -/
def blockMap (X : Input u t) : Mat (rows q t) (rows q t) :=
  Matrix.of fun x y =>
    let e := rowIndex hq t
    if (e x).1 = (e y).1 then
      ∑ v ∈ words (e x).1,
        (translation B v * X * (translation B v)ᵀ) (e x).2 (e y).2
    else 0

theorem blockMap_eq (X : Input u t) :
    blockMap hq B X = ∑ j, X (generatorIndex hq t j).1 (generatorIndex hq t j).2 •
      generators hq B j := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [blockMap, of_apply, Matrix.smul_apply, smul_eq_mul, generators, Function.comp_apply]
  rw [Equiv.sum_comp (generatorIndex hq t) (fun p => X p.1 p.2 *
    family (signOf B) words (rowIndex hq t) p x y)]
  simp only [family, of_apply]
  split
  · simp only [translation, Matrix.mul_apply, Matrix.transpose_apply, of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := words _)]
    refine sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp

theorem span_eq_range :
    (Submodule.span ℝ (Set.range (generators hq B)) : Set _) = Set.range (blockMap hq B) := by
  ext W
  change W ∈ Submodule.span ℝ (Set.range (generators hq B)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun ℝ]
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨Matrix.of fun a b => c ((generatorIndex hq t).symm (a,b)),?_⟩
    rw [blockMap_eq]
    simp
  · rintro ⟨X,rfl⟩
    exact ⟨_,(blockMap_eq hq B X).symm⟩

/-- The inequality of Korsky's Lemma 3.1 on its original domain. -/
def topMassBound : Prop :=
  ∀ X : Input u t,
    let W := blockMap hq B X
    let r := ⌊(2 * (q : ℝ)) ^ t * exp (-(t : ℝ) / (8 * q))⌋₊
    2 * (∑ i ∈ univ.filter (fun i => i.val < r), Gauss.svSq W i) ≤
      ∑ i, ∑ j, W i j ^ 2

theorem spread_iff_topMassBound :
    Gauss.Spread (generators hq B) (svCount q t) ↔ topMassBound hq B := by
  rw [svCount_eq]
  unfold Gauss.Spread topMassBound
  have h : ∀ W, W ∈ Submodule.span ℝ (Set.range (generators hq B)) ↔
      W ∈ Set.range (blockMap hq B) := Set.ext_iff.mp (span_eq_range hq B)
  simp only [h, Set.forall_mem_range]

end FiniteBorsuk.MatrixModel.Signed
