module

public import Reduction
public import Mathlib.Analysis.Quaternion

@[expose] public section
noncomputable section

namespace Finite44.Quaternionic
open Module
open scoped RealInnerProductSpace Quaternion

/-!
# Quaternionic reduction for the bound of 52 pieces

Five quaternionic coordinates give a traceless Hermitian projector in
44 real dimensions. The finite independence bound is an explicit input.
The analytic transfer and the quaternionic cap inequality are external.
-/

abbrev Vec := Fin 5 → ℍ
abbrev Indices := Fin 5 × Fin 5
abbrev Mat := PiLp 2 (fun _ : Indices => ℍ)

/-- Quaternionic Hermitian matrices of trace zero, with the real Frobenius norm. -/
def hermitian : Submodule ℝ Mat where
  carrier := {A | (∀ i j, star (A (i,j)) = A (j,i)) ∧ ∑ i, (A (i,i)).re = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha, sa⟩ ⟨hb, sb⟩
    constructor
    · intro i j
      simp only [PiLp.add_apply, star_add, ha i j, hb i j]
    · simp only [PiLp.add_apply, Quaternion.re_add, Finset.sum_add_distrib, sa, sb, add_zero]
  smul_mem' := by
    rintro c A ⟨ha, sa⟩
    constructor
    · intro i j
      simp only [PiLp.smul_apply, Quaternion.star_smul, ha i j]
    · simp only [PiLp.smul_apply, Quaternion.re_smul, smul_eq_mul, ← Finset.mul_sum, sa, mul_zero]

abbrev Diagonal := {i : Fin 5 // i ≠ 0}
abbrev Upper := {p : Indices // p.1 < p.2}

/-- Read four real diagonal entries and ten quaternionic entries. -/
private def readEntries : hermitian →ₗ[ℝ] ((Diagonal → ℝ) × (Upper → ℍ)) where
  toFun A := (fun i => (A.val (i.val, i.val)).re, fun p => A.val p.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readEntries_injective : Function.Injective readEntries := by
  intro A B h
  have upper (i j : Fin 5) (hij : i < j) : A.val (i,j) = B.val (i,j) :=
    congrFun (congrArg Prod.snd h) (⟨(i,j), hij⟩ : Upper)
  have diag (i : Fin 5) (hi : i ≠ 0) :
      (A.val (i,i)).re = (B.val (i,i)).re :=
    congrFun (congrArg Prod.fst h) (⟨i, hi⟩ : Diagonal)
  have head : (A.val (0,0)).re = (B.val (0,0)).re := by
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin 5), (A.val (i,i)).re =
        ∑ i ∈ Finset.univ.erase (0 : Fin 5), (B.val (i,i)).re :=
      Finset.sum_congr rfl fun i hi => diag i (Finset.mem_erase.mp hi).1
    have ha := A.property.2
    have hb := B.property.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 5)), hsum] at ha
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 5))] at hb
    exact add_left_cancel (ha.trans hb.symm)
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨i,j⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact upper i j hij
  · have heq : (A.val (i,i)).re = (B.val (i,i)).re := by
      by_cases hi : i = 0
      · exact hi.symm ▸ head
      exact diag i hi
    exact (Quaternion.star_eq_self.mp (A.property.1 i i)).trans
      ((congrArg Quaternion.coe heq).trans (Quaternion.star_eq_self.mp (B.property.1 i i)).symm)
  · rw [← A.property.1 j i, ← B.property.1 j i, upper j i hji]

theorem dim_le : finrank ℝ hermitian ≤ 44 := by
  have hd : Fintype.card Diagonal = 4 := by
    rw [Fintype.card_subtype]
    decide +kernel
  have hu : Fintype.card Upper = 10 := by
    rw [Fintype.card_subtype]
    decide +kernel
  refine (LinearMap.finrank_le_finrank_of_injective readEntries_injective).trans_eq ?_
  rw [Module.finrank_prod, Module.finrank_pi, hd, Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four, hu]

def embed : hermitian →ₗᵢ[ℝ] Space := by
  classical
  let e := Fin.castLEEmb dim_le
  let b := (EuclideanSpace.basisFun (Fin 44) ℝ).orthonormal.comp e e.injective
  let S := Finset.univ (α := Fin (finrank ℝ hermitian))
  let h : Fin (finrank ℝ hermitian) ≃ ↥S := Fintype.equivOfCardEq (by simp [S])
  let f := (stdOrthonormalBasis ℝ hermitian).equiv (OrthonormalBasis.span b S) h
  exact (Submodule.subtypeₗᵢ _).comp f.toLinearIsometry

/-- Hermitian form on the right vector space. -/
def form (x y : Vec) : ℍ := ∑ i, star (x i) * y i

def lengthSq (x : Vec) : ℝ := ∑ i, Quaternion.normSq (x i)

theorem lengthSq_pos {x : Vec} (hx : x ≠ 0) : 0 < lengthSq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => Quaternion.normSq_nonneg)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne Quaternion.normSq_nonneg
      (Quaternion.normSq_ne_zero.mpr hi).symm⟩

theorem form_self (x : Vec) : form x x = ↑(lengthSq x) := by
  simp only [form, lengthSq, Quaternion.star_mul_self]
  exact (map_sum (algebraMap ℝ ℍ) (fun i => Quaternion.normSq (x i)) Finset.univ).symm


def outer (x : Vec) : Mat := WithLp.toLp 2 fun p => x p.1 * star (x p.2)

private theorem re_sum (f : Fin 5 → ℍ) :
    (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f Finset.univ

private theorem re_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- The order of multiplication matters. Only the real part is cyclic. -/
theorem outer_gram (x y : Vec) : ⟪outer x, outer y⟫ = Quaternion.normSq (form x y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Quaternion.re_coe (Quaternion.normSq _),
    ← Quaternion.star_mul_self]
  unfold form
  rw [star_sum, Finset.sum_mul_sum, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((x i * star (x j)) * star (y i * star (y j))).re = _
  rw [star_mul, star_star, ← mul_assoc, re_comm _ (star (y i)), star_mul, star_star]
  simp only [mul_assoc]

def center : Mat := WithLp.toLp 2 fun p =>
  if p.1 = p.2 then ((1 / 5 : ℝ) : ℍ) else 0

def proj (x : Vec) : Mat := (lengthSq x)⁻¹ • outer x

def projector (x : Vec) : Mat := proj x - center

theorem projector_mem {x : Vec} (hx : x ≠ 0) : projector x ∈ hermitian := by
  constructor
  · intro i j
    simp only [projector, proj, outer, center, PiLp.sub_apply, PiLp.smul_apply,
      star_sub, Quaternion.star_smul, star_mul, star_star,
      apply_ite star, Quaternion.star_coe, star_zero, eq_comm (a := i)]
  · simp only [projector, proj, outer, center, PiLp.sub_apply, PiLp.smul_apply,
      Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul, ite_true,
      Quaternion.self_mul_star, Quaternion.re_coe, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (lengthSq x)⁻¹ * lengthSq x - (↑(5 : ℕ) : ℝ) * (1 / 5) = 0
    rw [inv_mul_cancel₀ (lengthSq_pos hx).ne']
    norm_num

theorem proj_gram (x y : Vec) :
    ⟪proj x, proj y⟫ = Quaternion.normSq (form x y) / (lengthSq x * lengthSq y) := by
  unfold proj
  rw [real_inner_smul_left, real_inner_smul_right, outer_gram, div_eq_mul_inv, mul_inv_rev]
  ring

theorem proj_norm_sq {x : Vec} (hx : x ≠ 0) : ‖proj x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, proj_gram, form_self, Quaternion.normSq_coe, sq]
  exact div_self (mul_pos (lengthSq_pos hx) (lengthSq_pos hx)).ne'

theorem projector_dist_sq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (projector x) (projector y) ^ 2 =
      2 - 2 * Quaternion.normSq (form x y) / (lengthSq x * lengthSq y) := by
  rw [dist_eq_norm, projector, projector, sub_sub_sub_cancel_right, norm_sub_sq_real,
    proj_norm_sq hx, proj_norm_sq hy, proj_gram]
  ring

def point (x : Vec) (hx : x ≠ 0) : Space := embed ⟨projector x, projector_mem hx⟩

theorem point_dist_sq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x hx) (point y hy) ^ 2 =
      2 - 2 * Quaternion.normSq (form x y) / (lengthSq x * lengthSq y) := by
  unfold point
  rw [embed.isometry.dist_eq]
  exact projector_dist_sq hx hy

theorem point_dist_le {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (point x hx) (point y hy) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt dist_nonneg (by norm_num), point_dist_sq]
  exact sub_le_self _ (div_nonneg (mul_nonneg zero_le_two Quaternion.normSq_nonneg)
    (mul_pos (lengthSq_pos hx) (lengthSq_pos hy)).le)

theorem point_dist_eq {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0) (h : form x y = 0) :
    dist (point x hx) (point y hy) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [point_dist_sq, Real.sq_sqrt (by norm_num), h]
  simp

section FiniteFamily

variable {ι : Type*} [Fintype ι]

def Independent (v : ι → Vec) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → form (v i) (v j) ≠ 0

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
    (h : 51 * independenceNumber v < Fintype.card ι) (c : ι → Fin 51) :
    ∃ i j, c i = c j ∧ form (v i) (v j) = 0 := by
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c
    (n := independenceNumber v) (by simpa using h)
  by_contra hn
  apply ha.not_ge
  apply card_le_independenceNumber
  intro i hi j hj _ hzero
  exact hn ⟨i, j, (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm, hzero⟩

/-- A finite set of diameter √2 admitting no cover by 51 subsets of smaller
diameter. No disjointness condition is imposed on the covering subsets. -/
def Counterexample : Prop :=
  ∃ S : Set Space, S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
    ¬ ∃ P : Fin 51 → Set Space, (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S

theorem reduction_nat (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : 51 * independenceNumber v < Fintype.card ι) : Counterexample := by
  let p (i : ι) := point (v i) (hv i)
  have reaches (c : ι → Fin 51) :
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
    (h : (independenceNumber v : ℝ) / Fintype.card ι < 1 / 51) : Counterexample := by
  apply reduction_nat v hv
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_lt_div_iff₀ hpos (by norm_num), one_mul, mul_comm] at h
  exact_mod_cast h

end FiniteFamily

/-- The measure of a quaternionic cap in projective dimension four
is assumed to be 5/256. This is the needed strict numerical comparison. -/
theorem cap_lt : (5 : ℝ) / 256 < 1 / 51 := by norm_num

/-- A one-sided approximation to the explicit cap fraction suffices.
The hypothesis here is the input from the transfer and quaternionic cap theorems. -/
theorem reduction_of_approximation
    (approximate : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → Vec,
      (∀ i, v i ≠ 0) ∧ (independenceNumber v : ℝ) / n <
        5 / 256 + ε) : Counterexample := by
  obtain ⟨n, hn, v, hv, h⟩ := approximate _ (sub_pos.mpr cap_lt)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply reduction v hv
  rw [Fintype.card_fin]
  linarith only [h]

end Finite44.Quaternionic


