module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The conditional finite reduction in dimension 44

The input is a finite indexed family of nonzero real 9-vectors for which
45 times the largest independent subfamily size is strictly below the
family size.  Indices may repeat a line.  The conclusion concerns an
actual finite subset of Euclidean 44-space and its metric diameter.
The cap theorem and the existence of the input family are separate inputs.
-/

@[expose] public section
noncomputable section

namespace Finite44
open Module

/-- Arithmetic comparison for the closed form of the double-cap fraction. -/
theorem cap_lt : 1 - 177 / (128 * Real.sqrt 2) < (1 : ℝ) / 45 := by
  have bound : Real.sqrt 2 < (177 * 45 : ℝ) / (128 * 44) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  linarith

abbrev Vec := Fin 9 → ℝ
abbrev PairIdx := Fin 9 × Fin 9
abbrev Mat := EuclideanSpace ℝ PairIdx
abbrev Space := EuclideanSpace ℝ (Fin 44)

def dot (x y : Vec) : ℝ := ∑ i, x i * y i

theorem dot_pos {x : Vec} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Matrices with the Euclidean norm on all 81 entries. -/
def tracelessSymmetric : Submodule ℝ Mat where
  carrier := {A | (∀ i j, A (i,j) = A (j,i)) ∧ ∑ i, A (i,i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, sa⟩ ⟨hb, sb⟩
    constructor
    · intro i j
      simp only [PiLp.add_apply, ha i j, hb i j]
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, sa, sb, add_zero]
  smul_mem' := by
    rintro c A ⟨ha, sa⟩
    constructor
    · intro i j
      simp only [PiLp.smul_apply, ha i j]
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, sa, mul_zero]

/-- The upper triangle apart from the first diagonal entry. -/
abbrev Slots := {p : PairIdx // p.1 ≤ p.2 ∧ p ≠ (0,0)}

private def readSlots : tracelessSymmetric →ₗ[ℝ] (Slots → ℝ) where
  toFun A p := A.val p.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readSlots_injective : Function.Injective readSlots := by
  intro A B h
  have upper (i j : Fin 9) (hij : i ≤ j) (hne : (i,j) ≠ (0,0)) :
      A.val (i,j) = B.val (i,j) :=
    congrFun h (⟨(i,j), hij, hne⟩ : Slots)
  have head : A.val (0,0) = B.val (0,0) := by
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin 9), A.val (i,i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin 9), B.val (i,i) := by
      refine Finset.sum_congr rfl fun i hi => upper i i le_rfl ?_
      exact fun e => (Finset.mem_erase.mp hi).1 (congrArg Prod.fst e)
    have ha := A.property.2
    have hb := B.property.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 9)), hsum] at ha
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 9))] at hb
    exact add_left_cancel (ha.trans hb.symm)
  apply Subtype.ext
  ext ⟨i,j⟩
  by_cases hz : (i,j) = (0,0)
  · exact hz.symm ▸ head
  rcases le_total i j with hij | hji
  · exact upper i j hij hz
  · rw [A.property.1 i j, B.property.1 i j]
    exact upper j i hji (fun h' => hz (congrArg Prod.swap h'))

theorem dim_le : finrank ℝ tracelessSymmetric ≤ 44 := by
  have slots : Fintype.card Slots = 44 := by
    rw [Fintype.card_subtype]
    decide +kernel
  exact (LinearMap.finrank_le_finrank_of_injective readSlots_injective).trans_eq
    ((Module.finrank_fintype_fun_eq_card ℝ).trans slots)

/-- Map an orthonormal basis to the first coordinate vectors in dimension 44. -/
def embed : tracelessSymmetric →ₗᵢ[ℝ] Space := by
  classical
  let e := Fin.castLEEmb dim_le
  let b := (EuclideanSpace.basisFun (Fin 44) ℝ).orthonormal.comp e e.injective
  let S := Finset.univ (α := Fin (finrank ℝ tracelessSymmetric))
  let h : Fin (finrank ℝ tracelessSymmetric) ≃ ↥S := Fintype.equivOfCardEq (by simp [S])
  let f := (stdOrthonormalBasis ℝ tracelessSymmetric).equiv (OrthonormalBasis.span b S) h
  exact (Submodule.subtypeₗᵢ _).comp f.toLinearIsometry


def outer (x : Vec) (p : PairIdx) : ℝ := x p.1 * x p.2 / dot x x

/-- The orthogonal projector with a common translation by minus one ninth
of the identity. -/
def projector (x : Vec) : Mat :=
  WithLp.toLp 2 fun p => outer x p - if p.1 = p.2 then 1 / 9 else 0

theorem projector_mem {x : Vec} (hx : x ≠ 0) : projector x ∈ tracelessSymmetric := by
  constructor
  · intro i j
    simp only [projector, PiLp.toLp_apply, outer, mul_comm (x i) (x j), eq_comm (a := i)]
  · simp only [projector, PiLp.toLp_apply, outer, ite_true, Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change dot x x / dot x x - (↑(9 : ℕ) : ℝ) * 1 / 9 = 0
    rw [div_self (dot_pos hx).ne']
    norm_num

private theorem outer_pairing (x y : Vec) :
    ∑ p, outer x p * outer y p = dot x y ^ 2 / (dot x x * dot y y) := by
  unfold outer dot
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_div_comm]
  dsimp
  ring

theorem projector_dist_sq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (projector x) (projector y) ^ 2 =
      2 - 2 * dot x y ^ 2 / (dot x x * dot y y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ p, (outer x p * outer x p + outer y p * outer y p -
          2 * (outer x p * outer y p)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [PiLp.sub_apply, projector]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        outer_pairing, outer_pairing, outer_pairing]
      have hxx : dot x x ^ 2 / (dot x x * dot x x) = 1 := by
        rw [sq, div_self (mul_pos (dot_pos hx) (dot_pos hx)).ne']
      have hyy : dot y y ^ 2 / (dot y y * dot y y) = 1 := by
        rw [sq, div_self (mul_pos (dot_pos hy) (dot_pos hy)).ne']
      rw [hxx, hyy]
      ring

def point (x : Vec) (hx : x ≠ 0) : Space := embed ⟨projector x, projector_mem hx⟩

theorem point_dist_sq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x hx) (point y hy) ^ 2 =
      2 - 2 * dot x y ^ 2 / (dot x x * dot y y) := by
  unfold point
  rw [embed.isometry.dist_eq]
  exact projector_dist_sq hx hy

theorem point_dist_le {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x hx) (point y hy) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt dist_nonneg (by norm_num), point_dist_sq]
  exact sub_le_self _ (div_nonneg (by positivity) (mul_pos (dot_pos hx) (dot_pos hy)).le)

theorem point_dist_eq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) (h : dot x y = 0) :
    dist (point x hx) (point y hy) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [point_dist_sq, Real.sq_sqrt (by norm_num), h]
  simp


section FiniteFamily

variable {ι : Type*} [Fintype ι]

def Independent (v : ι → Vec) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (v i) (v j) ≠ 0

/-- The largest cardinality of a subfamily containing no perpendicular pair. -/
def independenceNumber (v : ι → Vec) : ℕ := by
  classical
  exact (Finset.univ.filter (Independent v)).sup Finset.card

theorem card_le_independenceNumber {v : ι → Vec} {s : Finset ι} (hs : Independent v s) :
    s.card ≤ independenceNumber v := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

theorem monochromatic_pair {v : ι → Vec}
    (h : 45 * independenceNumber v < Fintype.card ι) (c : ι → Fin 45) :
    ∃ i j, c i = c j ∧ dot (v i) (v j) = 0 := by
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c
    (n := independenceNumber v) (by simpa using h)
  by_contra hn
  apply ha.not_ge
  apply card_le_independenceNumber
  intro i hi j hj _ hzero
  exact hn ⟨i, j, (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm, hzero⟩

/-- A finite set of diameter √2 admitting no cover by 45 subsets of smaller
diameter. No disjointness condition is imposed on the covering subsets. -/
def Counterexample : Prop :=
  ∃ S : Set Space, S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
    ¬ ∃ P : Fin 45 → Set Space, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S

theorem reduction_nat (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : 45 * independenceNumber v < Fintype.card ι) : Counterexample := by
  let p (i : ι) := point (v i) (hv i)
  have reaches (c : ι → Fin 45) :
      ∃ i j, c i = c j ∧ dist (p i) (p j) = Real.sqrt 2 := by
    obtain ⟨i, j, hij, hzero⟩ := monochromatic_pair h c
    exact ⟨i, j, hij, point_dist_eq (hv i) (hv j) hzero⟩
  have fin : (Set.range p).Finite := Set.finite_range p
  have diameter : Metric.diam (Set.range p) = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact point_dist_le (hv i) (hv j)
    · obtain ⟨i, j, _, hdist⟩ := reaches (fun _ => 0)
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem fin.isBounded (Set.mem_range_self i)
        (Set.mem_range_self j)
  refine ⟨Set.range p, fin, diameter, ?_⟩
  rintro ⟨P, hP, hsmall⟩
  have covers (i : ι) : ∃ a, p i ∈ P a := by
    rw [← Set.mem_iUnion, hP]
    exact Set.mem_range_self i
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice covers
  obtain ⟨i, j, hij, hdist⟩ := reaches c
  have sub : P (c j) ⊆ Set.range p := by
    rw [← hP]
    exact Set.subset_iUnion P (c j)
  have hi : p i ∈ P (c j) := hij ▸ hc i
  have lower := Metric.dist_le_diam_of_mem (fin.subset sub).isBounded hi (hc j)
  rw [hdist, ← diameter] at lower
  exact (hsmall (c j)).not_ge lower

/-- The explicit ratio hypothesis is the only combinatorial input. -/
theorem reduction [Nonempty ι] (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : (independenceNumber v : ℝ) / Fintype.card ι < 1 / 45) : Counterexample := by
  apply reduction_nat v hv
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_lt_div_iff₀ hpos (by norm_num), one_mul, mul_comm] at h
  exact_mod_cast h

end FiniteFamily

/-- A one-sided approximation to the explicit cap fraction suffices.
The hypothesis here is the input from the transfer and double-cap theorems. -/
theorem reduction_of_approximation
    (approximate : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → Vec,
      (∀ i, v i ≠ 0) ∧ (independenceNumber v : ℝ) / n <
        1 - 177 / (128 * Real.sqrt 2) + ε) : Counterexample := by
  obtain ⟨n, hn, v, hv, h⟩ := approximate _ (sub_pos.mpr cap_lt)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply reduction v hv
  rw [Fintype.card_fin]
  linarith only [h]

end Finite44

