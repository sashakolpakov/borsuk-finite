module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The rational lines of the projector variety

Over every field of characteristic zero, the three equations of Y recover
exactly one projective line, by taking the image of the matrix. Conversely
the projector formula works on the complement of the isotropic quadric.
The proof uses the bilinear dot product, including over fields where the
quadric does have points.
-/
@[expose] public noncomputable section
open Matrix Module
open scoped LinearAlgebra.Projectivization
namespace FiniteBorsuk.ProjectorVariety

abbrev V (K : Type*) := Fin 9 → K
abbrev Mat (K : Type*) := Matrix (Fin 9) (Fin 9) K

def Y (K : Type*) [Field K] :=
  {A : Mat K // A.IsSymm ∧ A * A = A ∧ A.trace = 1}

variable {K : Type*} [Field K]

def Q (x : V K) := x ⬝ᵥ x

def projector (x : V K) : Mat K :=
  Matrix.of fun i j => x i * x j / Q x

theorem entry (x : V K) (i j : Fin 9) :
    projector x i j = x i * x j / Q x := rfl

theorem q_ne_zero {x : V K} (h : Q x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (zero_dotProduct _)

def ofVector (x : V K) (h : Q x ≠ 0) : Y K := by
  refine ⟨projector x,?_,?_,?_⟩
  · show (projector x)ᵀ = projector x
    ext i j
    rw [transpose_apply,entry,entry,mul_comm]
  · ext i j
    rw [Matrix.mul_apply]
    calc
      _ = ∑ k, (x i*x j/(Q x)^2)*(x k*x k) :=
        Finset.sum_congr rfl fun k _ => by rw [entry,entry]; ring
      _ = _ := by
        rw [← Finset.mul_sum,entry]
        change x i*x j/(Q x)^2 * Q x = x i*x j/Q x
        field_simp
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply,entry,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ h

theorem fixes (x : V K) (h : Q x ≠ 0) : projector x *ᵥ x = x := by
  funext i
  rw [mulVec,dotProduct]
  calc
    _ = ∑ k, (x i / Q x)*(x k*x k) :=
      Finset.sum_congr rfl fun k _ => by rw [entry]; ring
    _ = x i := by
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ h

theorem idempotent (P : Y K) : IsIdempotentElem P.val.toLin' := by
  change P.val.toLin'.comp P.val.toLin' = P.val.toLin'
  rw [← Matrix.toLin'_mul,P.property.2.1]

theorem image_fixed (P : Y K) {x : V K} (hx : x ∈ LinearMap.range P.val.toLin') :
    P.val *ᵥ x = x := by
  obtain ⟨y,rfl⟩ := hx
  rw [Matrix.toLin'_apply,mulVec_mulVec,P.property.2.1]

theorem image_orthogonal_kernel (P : Y K) {x y : V K}
    (hx : x ∈ LinearMap.range P.val.toLin') (hy : y ∈ LinearMap.ker P.val.toLin') :
    x ⬝ᵥ y = 0 := by
  have h : P.val *ᵥ y = 0 := hy
  rw [dotProduct_comm,← image_fixed P hx,P.property.1.dotProduct_mulVec_comm,h,dotProduct_zero]

variable [CharZero K]

theorem image_dimension (P : Y K) : finrank K (LinearMap.range P.val.toLin') = 1 := by
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr (idempotent P)).trace
  rw [Matrix.trace_toLin'_eq,P.property.2.2] at h
  exact_mod_cast h.symm

theorem rank_one (P : Y K) : P.val.rank = 1 := image_dimension P

/-- The coefficients of the columns relative to a nonzero image vector
are pinned by symmetry. In particular this works before division by Q. -/
theorem column (P : Y K) {x : V K} (hx : x ∈ LinearMap.range P.val.toLin')
    (hx' : x ≠ 0) (j : Fin 9) :
    ∃ c : K, c • x = P.val.col j ∧ c * Q x = x j := by
  have mem : P.val.col j ∈ LinearMap.range P.val.toLin' :=
    ⟨Pi.single j 1,mulVec_single_one P.val j⟩
  rw [eq_span_singleton_of_mem_of_finrank_eq_one (image_dimension P) hx hx'] at mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  refine ⟨c,hc,?_⟩
  have e : x ⬝ᵥ P.val *ᵥ Pi.single j 1 = Pi.single j 1 ⬝ᵥ P.val *ᵥ x :=
    P.property.1.dotProduct_mulVec_comm
  rw [mulVec_single_one,← hc,dotProduct_smul, image_fixed P hx,single_dotProduct,one_mul] at e
  exact e

theorem image_anisotropic (P : Y K) {x : V K}
    (hx : x ∈ LinearMap.range P.val.toLin') (hx' : x ≠ 0) : Q x ≠ 0 := by
  intro h
  apply hx'
  funext j
  obtain ⟨c,_,e⟩ := column P hx hx' j
  exact e.symm.trans (by rw [h,mul_zero]; rfl)

theorem recover (P : Y K) {x : V K}
    (hx : x ∈ LinearMap.range P.val.toLin') (hx' : x ≠ 0) :
    projector x = P.val := by
  have h := image_anisotropic P hx hx'
  ext i j
  obtain ⟨c,hc,e⟩ := column P hx hx' j
  have u : c * x i = P.val i j := congrFun hc i
  rw [entry,← u,div_eq_iff h,← e]
  ring

def imageLine (P : Y K) : ℙ K (V K) :=
  Projectivization.mk'' _ (image_dimension P)

theorem imageLine_submodule (P : Y K) :
    (imageLine P).submodule = LinearMap.range P.val.toLin' :=
  Projectivization.submodule_mk'' _ _

theorem rep_mem (P : Y K) : (imageLine P).rep ∈ LinearMap.range P.val.toLin' := by
  rw [← imageLine_submodule P,(imageLine P).submodule_eq]
  exact Submodule.mem_span_singleton_self _

theorem line_ofVector (x : V K) (h : Q x ≠ 0) :
    imageLine (ofVector x h) = Projectivization.mk K x (q_ne_zero h) := by
  apply Projectivization.submodule_injective
  rw [imageLine_submodule,Projectivization.submodule_mk]
  exact eq_span_singleton_of_mem_of_finrank_eq_one (image_dimension _)
    ⟨x,fixes x h⟩ (q_ne_zero h)

def lines (K : Type*) [Field K] [CharZero K] :
    Y K ≃ {l : ℙ K (V K) // Q l.rep ≠ 0} where
  toFun P := ⟨imageLine P,image_anisotropic P (rep_mem P) (imageLine P).rep_nonzero⟩
  invFun l := ofVector l.val.rep l.property
  left_inv P := Subtype.ext (recover P (rep_mem P) (imageLine P).rep_nonzero)
  right_inv l := Subtype.ext ((line_ofVector l.val.rep l.property).trans l.val.mk_rep)

/-- Over the rationals there is no excluded line. -/
theorem rational_nonisotropic {x : V ℚ} (h : x ≠ 0) : Q x ≠ 0 :=
  mt dotProduct_self_eq_zero.mp h

def rationalLines : Y ℚ ≃ ℙ ℚ (V ℚ) where
  toFun := imageLine
  invFun l := ofVector l.rep (rational_nonisotropic l.rep_nonzero)
  left_inv P := Subtype.ext (recover P (rep_mem P) (imageLine P).rep_nonzero)
  right_inv l := (line_ofVector _ _).trans l.mk_rep

end FiniteBorsuk.ProjectorVariety
