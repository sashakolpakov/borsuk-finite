module

public import FiniteBorsuk.BicliqueVarietyFrames

/-! Projective coordinates on each of the two blocks of ten columns.
In pivot column j we normalize the j-th coordinate to one. Thus the
all-zero affine input has identity pivot minors, over any field. -/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {m n r d : ℕ}

/-- Choose pivots and one coordinate per column for normalization. -/
structure Block (r : ℕ) where
  pivot : Fin r → Fin 10
  lead : Fin 10 → Fin r
  law : ∀ i, lead (pivot i) = i

namespace Block

theorem exists_block (hr : 1 ≤ r) (hr' : r ≤ 10) : Nonempty (Block r) := by
  refine ⟨Fin.castLE hr', fun j => if hj : j.val < r then ⟨j.val,hj⟩ else ⟨0,hr⟩, ?_⟩
  intro i
  simp [i.isLt]

variable (B : Block r)

def E : Mat K 10 r := pick B.pivot

abbrev Off := {w : Fin r × Fin 10 // ¬ w.1 = B.lead w.2}

theorem card_off : Fintype.card B.Off = r * 10 - 10 := by
  let e : {w : Fin r × Fin 10 // w.1 = B.lead w.2} ≃ Fin 10 :=
    ⟨fun u => u.1.2, fun j => ⟨(B.lead j,j),rfl⟩,
      fun u => Subtype.ext (Prod.ext u.2.symm rfl),fun j => rfl⟩
  unfold Off
  rw [Fintype.card_subtype_compl,Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

def pack (x : B.Off → K) : Mat K r 10 :=
  Matrix.of fun i j => if h : i = B.lead j then 1 else x ⟨(i,j),h⟩

@[simp] theorem lead_pack (x : B.Off → K) (j : Fin 10) : B.pack x (B.lead j) j = 1 :=
  dite_eq_left rfl

theorem pack_zero : B.pack (0 : B.Off → K) * (B.E (K:=K)) = (1 : Mat K r r) := by
  ext i j
  rw [E,mul_pick,pack,of_apply,one_apply]
  by_cases h : i = B.lead (B.pivot j)
  · rw [dite_eq_left h,ite_eq_left (h.trans (B.law j))]
  · rw [dite_eq_right h,ite_eq_right (fun e => h (e.trans (B.law j).symm))]
    rfl

def unpack (X : Mat K r 10) (i : B.Off) :=
  X i.val.1 i.val.2 / X (B.lead i.val.2) i.val.2

theorem unpack_pack (x : B.Off → K) : B.unpack (B.pack x) = x := by
  funext i
  rw [unpack,lead_pack,div_one,pack,of_apply,dite_eq_right i.property]

def Good (X : Mat K r 10) : Prop :=
  (X * (B.E (K:=K))).det ≠ 0 ∧ ∀ j, X (B.lead j) j ≠ 0

theorem pack_unpack {X : Mat K r 10} (h : B.Good X) :
    B.pack (B.unpack X) = X * diagonal (fun j => (X (B.lead j) j)⁻¹) := by
  ext i j
  rw [mul_diagonal,pack,of_apply]
  by_cases he : i = B.lead j
  · rw [dite_eq_left he,he,mul_inv_cancel₀ (h.2 j)]
  · rw [dite_eq_right he]
    exact div_eq_mul_inv _ _

theorem good_scale {X : Mat K r 10} {u : Fin 10 → K} (hu : ∀ j, u j ≠ 0)
    (h : B.Good X) : B.Good (X * diagonal u) := by
  constructor
  · have he : X * diagonal u * (B.E (K:=K)) = (X * (B.E (K:=K))) * diagonal (fun i => u (B.pivot i)) := by
      ext i j
      simp only [E,mul_pick,mul_diagonal]
    rw [he,det_mul,det_diagonal]
    exact mul_ne_zero h.1 (Finset.prod_ne_zero_iff.mpr fun i _ => hu _)
  · intro j
    rw [mul_diagonal]
    exact mul_ne_zero (h.2 j) (hu j)

theorem unpack_scale {X : Mat K r 10} {u : Fin 10 → K} (hu : ∀ j, u j ≠ 0) :
    B.unpack (X * diagonal u) = B.unpack X := by
  funext i
  rw [unpack,unpack,mul_diagonal,mul_diagonal,mul_div_mul_right _ _ (hu _)]

theorem poly_pack {α ι : Type*} {c : α → ι → K} {f : α → B.Off → K}
    (h : ∀ i, Poly c (fun x => f x i)) : PolyMat c (fun x => B.pack (f x)) := by
  intro i j
  by_cases he : i = B.lead j
  · subst i; simp only [lead_pack]; exact .const _
  · simp only [pack,of_apply,dite_eq_right he]
    exact h _

/-- A single polynomial cuts out the complement of the good locus. -/
def test (X : Mat K r 10) := (X * (B.E (K:=K))).det * ∏ j, X (B.lead j) j

theorem good_iff (X : Mat K r 10) : B.Good X ↔ B.test X ≠ 0 := by
  simp [test,Good,Finset.prod_ne_zero_iff]

theorem poly_test {α ι : Type*} {c : α → ι → K} {X : α → Mat K r 10}
    (h : PolyMat c X) : Poly c (fun x => B.test (X x)) :=
  ((h.mul (.const (B.E (K:=K)))).det).mul (Poly.prod (a := fun j x => X x (B.lead j) j)
    (fun j => h (B.lead j) j))

end Block
end Biclique.Variety
