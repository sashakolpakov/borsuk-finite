module

public import FiniteBorsuk.ProjectorVariety
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Eight-coordinate charts on the projector equations

The chart at zero is the one with representative x₀ = 1. At any pivot,
the forward formula has denominator 1 + ∑ uⱼ², and the inverse formula
has denominator Aᵢᵢ. These nine charts cover all solutions, including
over characteristic-zero extensions of ℚ.
-/
@[expose] public noncomputable section
namespace FiniteBorsuk.ProjectorVariety
open Matrix

abbrev Param (K : Type*) := Fin 8 → K

theorem parameter_dimension (K : Type*) [Field K] :
    Module.finrank K (Param K) = 8 := by simp [Param]

variable {K : Type*} [Field K]

def representative (i : Fin 9) (u : Param K) : V K :=
  Fin.insertNth (α:=fun _ => K) i 1 u

@[simp] theorem pivot (i : Fin 9) (u : Param K) : representative i u i = 1 :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem other (i : Fin 9) (u : Param K) (j : Fin 8) :
    representative i u (i.succAbove j) = u j :=
  Fin.insertNth_apply_succAbove _ _ _ _

def denominator (u : Param K) : K := 1 + ∑ j, u j * u j

theorem q_chart (i : Fin 9) (u : Param K) : Q (representative i u) = denominator u := by
  rw [Q,dotProduct,Fin.sum_univ_succAbove _ i]
  simp only [pivot,other,one_mul,denominator]

def coordinates (i : Fin 9) (A : Mat K) : Param K :=
  fun j => A (i.succAbove j) i / A i i

theorem representative_column (i : Fin 9) {A : Mat K} (ha : A i i ≠ 0) :
    representative i (coordinates i A) = (A i i)⁻¹ • A.col i := by
  rw [funext_iff,Fin.forall_iff_succAbove i]
  constructor
  · rw [pivot,Pi.smul_apply,smul_eq_mul]
    exact (inv_mul_cancel₀ ha).symm
  intro j
  rw [other,Pi.smul_apply,smul_eq_mul,mul_comm]
  exact div_eq_mul_inv _ _

theorem recover_coordinates (i : Fin 9) {u : Param K} (hu : denominator u ≠ 0) :
    coordinates i (projector (representative i u)) = u := by
  funext j
  rw [coordinates,entry,entry,q_chart,pivot,other]
  field_simp

theorem charts_cover (P : Y K) : ∃ i, P.val i i ≠ 0 := by
  by_contra! h
  have e : P.val.trace = 0 := by simp [Matrix.trace,h]
  exact one_ne_zero (P.property.2.2.symm.trans e)

def openParam (K : Type*) [Field K] := {u : Param K // denominator u ≠ 0}

def openY (K : Type*) [Field K] (i : Fin 9) := {P : Y K // P.val i i ≠ 0}

def encode (i : Fin 9) (u : openParam K) : openY K i := by
  have hu := u.property
  have h : Q (representative i u.val) ≠ 0 := (q_chart _ _).trans_ne hu
  refine ⟨ofVector _ h,?_⟩
  change projector (representative i u.val) i i ≠ 0
  rw [entry,pivot,one_mul]
  exact div_ne_zero one_ne_zero h


theorem normalized_image (i : Fin 9) (A : openY K i) :
    representative i (coordinates i A.val.val) ∈ LinearMap.range A.val.val.toLin' := by
  rw [representative_column i A.property]
  exact Submodule.smul_mem _ _ ⟨Pi.single i 1,mulVec_single_one A.val.val i⟩

theorem representative_ne_zero (i : Fin 9) (u : Param K) : representative i u ≠ 0 := by
  intro h
  exact one_ne_zero ((pivot i u).symm.trans (congrFun h i))

variable [CharZero K]

def decode (i : Fin 9) (A : openY K i) : openParam K :=
  ⟨coordinates i A.val.val,by
    rw [← q_chart i]
    exact image_anisotropic A.val (normalized_image i A) (representative_ne_zero i _)⟩

def chart (K : Type*) [Field K] [CharZero K] (i : Fin 9) : openParam K ≃ openY K i where
  toFun := encode i
  invFun := decode i
  left_inv u := Subtype.ext (recover_coordinates i u.property)
  right_inv A := Subtype.ext (Subtype.ext
    (recover A.val (normalized_image i A) (representative_ne_zero i _)))

theorem chart_entry (i : Fin 9) (u : openParam K) (j k : Fin 9) :
    (chart K i u).val.val j k =
      representative i u.val j * representative i u.val k / denominator u.val := by
  rw [← q_chart i]
  rfl

theorem chart_inverse (i : Fin 9) (A : openY K i) (j : Fin 8) :
    ((chart K i).symm A).val j = A.val.val (i.succAbove j) i / A.val.val i i := rfl

theorem denominator_rat (u : Param ℚ) : denominator u ≠ 0 := by
  rw [← q_chart 0]
  exact rational_nonisotropic (representative_ne_zero _ _)

def rationalChart (i : Fin 9) : Param ℚ ≃ openY ℚ i :=
  (show Param ℚ ≃ openParam ℚ from
    ⟨fun u => ⟨u,denominator_rat u⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩).trans (chart ℚ i)

end FiniteBorsuk.ProjectorVariety
