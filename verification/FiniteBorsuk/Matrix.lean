module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Finite sets from a weighted sample of matrices

For a family A of real square matrices let M be the sum of their Kronecker
squares. Given positive semidefiniteness, we factor M = Bᵀ B. The quadratic
map has one copy of the range of B for each ordered pair of columns.
Its normalized image is a subset of a Euclidean sphere.

The sample, its independence estimate and the properties of A are inputs.
The construction works for any real weights with positive total mass.
-/

@[expose] public section
noncomputable section

namespace FiniteBorsuk.MatrixModel

open Matrix Module
open scoped Kronecker MatrixOrder RealInnerProductSpace

abbrev Mat (k ℓ : ℕ) := Matrix (Fin k) (Fin ℓ) ℝ
abbrev Tensor (k : ℕ) := Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {k ℓ d : ℕ} {J : Type*}

/-- Sum of the column pairings, equal to the Frobenius product with XYᵀ. -/
def pairing (T : Mat k k) (X Y : Mat k ℓ) : ℝ :=
  ∑ a, (Xᵀ a) ⬝ᵥ T *ᵥ (Yᵀ a)

theorem pairing_eq (T : Mat k k) (X Y : Mat k ℓ) :
    pairing T X Y = ∑ i, ∑ j, T i j * (X * Yᵀ) i j := by
  simp only [pairing, mul_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun a _ => by ring

def Forbidden (A : J → Mat k k) (X Y : Mat k ℓ) : Prop :=
  ∀ j, pairing (A j) X Y = 0

/-- Simultaneous vanishing can be tested on the generating family. -/
theorem forbidden_iff_span {A : J → Mat k k} {X Y : Mat k ℓ} :
    Forbidden A X Y ↔ ∀ T ∈ Submodule.span ℝ (Set.range A), pairing T X Y = 0 := by
  constructor
  · intro h T hT
    induction hT using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      exact h j
    | zero => simp [pairing]
    | add a b _ _ ha hb =>
      rw [pairing_eq] at ha hb ⊢
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
    | smul r a _ ha =>
      rw [pairing_eq] at ha ⊢
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]
  · exact fun h j => h _ (Submodule.subset_span (Set.mem_range_self j))

theorem not_forbidden_self {A : J → Mat k k}
    (hI : (1 : Mat k k) ∈ Submodule.span ℝ (Set.range A))
    {X : Mat k ℓ} (hX : X ≠ 0) : ¬ Forbidden A X X := by
  intro h
  have hz := forbidden_iff_span.mp h 1 hI
  simp only [pairing, one_mulVec, dotProduct, transpose_apply] at hz
  obtain ⟨i, a, hi⟩ : ∃ i a, X i a ≠ 0 := by
    by_contra! hzero
    exact hX (Matrix.ext hzero)
  exact (Finset.sum_pos' (fun b _ => Finset.sum_nonneg
    (fun j _ => mul_self_nonneg (X j b))) ⟨a, Finset.mem_univ a,
      Finset.sum_pos' (fun j _ => mul_self_nonneg (X j a))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩⟩).ne' hz

variable [Fintype J]

def kernelMatrix (A : J → Mat k k) : Tensor k := ∑ j, A j ⊗ₖ A j

/-- A factor B of the same rank as M exists even when M is singular. -/
theorem factor {M : Tensor k} (hM : M.PosSemidef) :
    ∃ B : Tensor k, Bᵀ * B = M ∧ B.rank = M.rank := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  exact ⟨B, hB.symm, by rw [hB, rank_transpose_mul_self]⟩

abbrev Range (B : Tensor k) := LinearMap.range (toEuclideanLin B)
abbrev Blocks (B : Tensor k) (ℓ : ℕ) := PiLp 2 (fun _ : Fin ℓ × Fin ℓ => ↥(Range B))

theorem dim_blocks (B : Tensor k) (ℓ : ℕ) :
    finrank ℝ (Blocks B ℓ) = B.rank * ℓ ^ 2 := by
  have hr : finrank ℝ (Range B) = B.rank := by
    rw [Range, toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin]
  refine (WithLp.linearEquiv 2 ℝ ((Fin ℓ × Fin ℓ) → ↥(Range B))).finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype]
  simp [hr, sq, mul_comm]

def tensorVec (x y : Fin k → ℝ) (ij : Fin k × Fin k) : ℝ := x ij.1 * y ij.2

theorem tensorVec_pair (T : Mat k k) (x y z w : Fin k → ℝ) :
    tensorVec x y ⬝ᵥ (T ⊗ₖ T) *ᵥ tensorVec z w =
      (x ⬝ᵥ T *ᵥ z) * (y ⬝ᵥ T *ᵥ w) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, mul_mul_mul_comm (x i), Finset.sum_mul_sum]
  simp only [tensorVec, kronecker_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

def block (B : Tensor k) (v : Fin k × Fin k → ℝ) : Range B :=
  ⟨toEuclideanLin B (WithLp.toLp 2 v), WithLp.toLp 2 v, rfl⟩

theorem block_inner (B : Tensor k) (x y : Fin k × Fin k → ℝ) :
    ⟪block B x, block B y⟫ = x ⬝ᵥ (Bᵀ * B) *ᵥ y := by
  rw [real_inner_comm]
  change ⟪toEuclideanLin B (WithLp.toLp 2 y), toEuclideanLin B (WithLp.toLp 2 x)⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (B *ᵥ x) ⬝ᵥ B *ᵥ y = _
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

def W (B : Tensor k) (X : Mat k ℓ) : Blocks B ℓ :=
  WithLp.toLp 2 fun ab => block B (tensorVec (Xᵀ ab.1) (Xᵀ ab.2))

theorem W_inner {A : J → Mat k k} {B : Tensor k} (hB : Bᵀ * B = kernelMatrix A)
    (X Y : Mat k ℓ) :
    ⟪W B X, W B Y⟫ = ∑ j, pairing (A j) X Y ^ 2 := by
  simp only [W, PiLp.inner_apply, block_inner, hB, kernelMatrix,
    Matrix.sum_mulVec, dotProduct_sum, tensorVec_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, pairing, sq, Finset.sum_mul_sum]

theorem W_inner_zero_iff {A : J → Mat k k} {B : Tensor k}
    (hB : Bᵀ * B = kernelMatrix A) (X Y : Mat k ℓ) :
    ⟪W B X, W B Y⟫ = 0 ↔ Forbidden A X Y := by
  rw [W_inner hB, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  simp [Forbidden]

set_option synthInstance.maxHeartbeats 80000 in
theorem W_ne_zero {A : J → Mat k k} {B : Tensor k}
    (hB : Bᵀ * B = kernelMatrix A) (hI : (1 : Mat k k) ∈ Submodule.span ℝ (Set.range A))
    {X : Mat k ℓ} (hX : X ≠ 0) : W B X ≠ 0 := by
  intro h
  apply not_forbidden_self hI hX
  apply (W_inner_zero_iff hB X X).mp
  rw [h, inner_zero_left]

/-- Place a finite dimensional real inner product space into any larger dimension. -/
def embed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (h : finrank ℝ V ≤ d) : V →ₗᵢ[ℝ] Space d := by
  classical
  let e := Fin.castLEEmb h
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp e e.injective
  let s := Finset.univ (α := Fin (finrank ℝ V))
  let f : Fin (finrank ℝ V) ≃ ↥s := Fintype.equivOfCardEq (by simp [s])
  let g := (stdOrthonormalBasis ℝ V).equiv (OrthonormalBasis.span b s) f
  exact (Submodule.subtypeₗᵢ _).comp g.toLinearIsometry

/-- No choice of representatives is needed for this map. -/
def point {B : Tensor k} (f : Blocks B ℓ →ₗᵢ[ℝ] Space d) (X : Mat k ℓ) : Space d :=
  f (‖W B X‖⁻¹ • W B X)

theorem point_norm {B : Tensor k} (f : Blocks B ℓ →ₗᵢ[ℝ] Space d)
    {X : Mat k ℓ} (hX : W B X ≠ 0) : ‖point f X‖ = 1 := by
  rw [point, f.norm_map, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hX)

private theorem normalize_dist_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V →ₗᵢ[ℝ] Space d) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (f (‖x‖⁻¹ • x)) (f (‖y‖⁻¹ • y)) ^ 2 =
      2 - 2 * (‖x‖⁻¹ * (‖y‖⁻¹ * ⟪x, y⟫)) := by
  have hn {z : V} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  rw [f.isometry.dist_eq, dist_eq_norm, norm_sub_sq_real, hn hx, hn hy,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem normalized_dist {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V →ₗᵢ[ℝ] Space d) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hnn : 0 ≤ ⟪x, y⟫) :
    dist (f (‖x‖⁻¹ • x)) (f (‖y‖⁻¹ • y)) ≤ Real.sqrt 2 ∧
    (dist (f (‖x‖⁻¹ • x)) (f (‖y‖⁻¹ • y)) = Real.sqrt 2 ↔ ⟪x, y⟫ = 0) := by
  constructor
  · rw [Real.le_sqrt dist_nonneg (by norm_num), normalize_dist_sq f hx hy]
    exact sub_le_self _ (by positivity)
  · rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      normalize_dist_sq f hx hy, sub_eq_self]
    simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem point_dist {A : J → Mat k k} {B : Tensor k}
    (hB : Bᵀ * B = kernelMatrix A) (hI : (1 : Mat k k) ∈ Submodule.span ℝ (Set.range A))
    (f : Blocks B ℓ →ₗᵢ[ℝ] Space d) {X Y : Mat k ℓ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    dist (point f X) (point f Y) ≤ Real.sqrt 2 ∧
    (dist (point f X) (point f Y) = Real.sqrt 2 ↔ Forbidden A X Y) := by
  have hx := W_ne_zero hB hI hX
  have hy := W_ne_zero hB hI hY
  have hnn : 0 ≤ ⟪W B X, W B Y⟫ := by
    rw [W_inner hB]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := normalized_dist (V := Blocks B ℓ) f hx hy hnn
  exact ⟨h.1, h.2.trans (W_inner_zero_iff hB X Y)⟩

variable {ι : Type*} [Fintype ι] {m : ℕ}

def Independent (A : J → Mat k k) (X : ι → Mat k ℓ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ Forbidden A (X i) (X j)

omit [Fintype J] in
/-- The weighted hypothesis on all independent subfamilies forces a
monochromatic forbidden pair. -/
theorem monochromatic_pair {A : J → Mat k k} {X : ι → Mat k ℓ}
    {w : ι → ℝ} {a : ℝ} (htotal : 0 < ∑ i, w i)
    (hind : ∀ s : Finset ι, Independent A X s → ∑ i ∈ s, w i ≤ a * ∑ i, w i)
    (hgap : (m : ℝ) * a < 1) (c : ι → Fin m) :
    ∃ i j, c i = c j ∧ Forbidden A (X i) (X j) := by
  by_contra h
  have hi (b : Fin m) : Independent A X (Finset.univ.filter fun i => c i = b) := by
    intro i hi j hj hf
    exact h ⟨i, j, (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm, hf⟩
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hind _ (hi b))
  rw [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc] at hb
  exact (not_le_of_gt (mul_lt_of_lt_one_left htotal hgap)) hb

/-- The minimum number of pieces of strictly smaller diameter exceeds m
for some finite subset of the sphere in real dimension d. -/
def NeedsMore (d m : ℕ) : Prop :=
  ∃ S : Set (Space d), S.Finite ∧ (∀ x ∈ S, ‖x‖ = 1) ∧ Metric.diam S = Real.sqrt 2 ∧
    ¬ ∃ P : Fin m → Set (Space d), (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S

/-- The matrix-to-Euclidean reduction. The sample may repeat a point or
contain several matrices giving the same normalized image. -/
theorem reduction {A : J → Mat k k} {X : ι → Mat k ℓ}
    (hM : (kernelMatrix A).PosSemidef) (hI : (1 : Mat k k) ∈ Submodule.span ℝ (Set.range A))
    (hd : (kernelMatrix A).rank * ℓ ^ 2 ≤ d)
    (hX : ∀ i, X i ≠ 0) {w : ι → ℝ} {a : ℝ} (htotal : 0 < ∑ i, w i)
    (hind : ∀ s : Finset ι, Independent A X s → ∑ i ∈ s, w i ≤ a * ∑ i, w i)
    (hm : 0 < m) (hgap : (m : ℝ) * a < 1) : NeedsMore d m := by
  obtain ⟨B, hB, hr⟩ := factor hM
  let f := embed (V := Blocks B ℓ) (d := d) (by rw [dim_blocks, hr]; exact hd)
  let p (i : ι) := point f (X i)
  have reaches (c : ι → Fin m) :
      ∃ i j, c i = c j ∧ dist (p i) (p j) = Real.sqrt 2 := by
    obtain ⟨i, j, hij, hzero⟩ := monochromatic_pair htotal hind hgap c
    exact ⟨i, j, hij, (point_dist hB hI f (hX i) (hX j)).2.mpr hzero⟩
  have fin : (Set.range p).Finite := Set.finite_range p
  have diameter : Metric.diam (Set.range p) = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (point_dist hB hI f (hX i) (hX j)).1
    · obtain ⟨i, j, _, hdist⟩ := reaches (fun _ => ⟨0, hm⟩)
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem fin.isBounded (Set.mem_range_self i)
        (Set.mem_range_self j)
  refine ⟨Set.range p, fin, ?_, diameter, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact point_norm f (W_ne_zero hB hI (hX i))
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

end FiniteBorsuk.MatrixModel
