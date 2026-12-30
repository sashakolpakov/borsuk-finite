import FiniteBorsuk.RealSharpCover

/-!
# Metric coloring numbers

The finite Borsuk number uses the diameter of each finite set itself.
For each finite color class the pairwise strict inequalities imply a
strict diameter inequality since its diameter is attained.
-/

noncomputable section
open Set Real
open scoped Classical

namespace FiniteBorsuk.RealSharp

def unitColorable (n k : ℕ) : Prop :=
  ∃ c : E n → Fin k, ∀ x y, c x = c y → dist x y ≠ 1

def borsukColorable (n k : ℕ) : Prop :=
  ∀ X : Set (E n), X.Finite → ∃ c : E n → Fin k, ∀ x ∈ X, ∀ y ∈ X,
    c x = c y → x ≠ y → dist x y < Metric.diam X

def unitNumber (n : ℕ) : ℕ := sInf {k | unitColorable n k}

def sphereNumber (n : ℕ) : ℕ := sInf {k | sphereColorable n k}

def finiteBorsukNumber (n : ℕ) : ℕ := sInf {k | borsukColorable n k}

variable {n k : ℕ}

private def residue (m : ℕ) (x : ℝ) : Fin (m+2) :=
  ⟨(⌊x⌋ % ((m:ℤ)+2)).toNat, by
    have hp : 0 < (m:ℤ) + 2 := by omega
    have := Int.emod_lt_of_pos ⌊x⌋ hp
    omega⟩

private theorem close_residue {m : ℕ} {x y : ℝ} (h : residue m x = residue m y)
    (hd : |x-y| ≤ m) : |x-y| ≤ 1 := by
  have hmod : ⌊x⌋ % ((m:ℤ)+2) = ⌊y⌋ % ((m:ℤ)+2) := by
    have e := congrArg (fun t : Fin (m+2) => (t.val : ℤ)) h
    simpa [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (show (m:ℤ)+2 ≠ 0 by omega))] using e
  have he : |(⌊x⌋ : ℝ) - ⌊y⌋| < (m:ℝ) + 2 := by
    have hxy := abs_le.mp hd
    rw [abs_lt]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x,
      Int.floor_le y, Int.lt_floor_add_one y]
  have hh : |⌊x⌋ - ⌊y⌋| < (m:ℤ) + 2 := by exact_mod_cast he
  have hf : ⌊x⌋ = ⌊y⌋ := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp (show ⌊y⌋ ≡ ⌊x⌋ [ZMOD (m:ℤ)+2] from hmod.symm))
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (by omega : 0 ≤ (m:ℤ)+2)]
    exact hh
  have heq : (⌊x⌋ : ℝ) = ⌊y⌋ := by rw [hf]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x,
    Int.floor_le y, Int.lt_floor_add_one y]

theorem unit_exists (n : ℕ) : {k | unitColorable n k}.Nonempty := by
  let m := n + 1
  let f (x : E n) (i : Fin n) := residue m ((m:ℝ)*x i)
  refine ⟨_, Fintype.equivFin _ ∘ f, ?_⟩
  intro x y he hd
  have e := (Fintype.equivFin _).injective he
  have hb (i : Fin n) : (m:ℝ)^2 * ((x-y) i)^2 ≤ 1 := by
    have hu := PiLp.norm_apply_le (x-y) i
    rw [← dist_eq_norm, hd, Real.norm_eq_abs, PiLp.sub_apply] at hu
    have hmax : |(m:ℝ)*x i - m*y i| ≤ m := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) hu
    have hl := close_residue (congrFun e i) hmax
    rw [← mul_sub] at hl
    rw [PiLp.sub_apply, ← mul_pow]
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← dist_eq_norm, hd] at hsum
  simp only [one_pow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    m,Nat.cast_add,Nat.cast_one] at hsum
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem unit_minimum (n : ℕ) : unitColorable n (unitNumber n) :=
  Nat.sInf_mem (unit_exists n)

theorem borsuk_of_unit (h : unitColorable n k) : borsukColorable n k := by
  obtain ⟨c,hc⟩ := h
  intro X hX
  refine ⟨fun x => c ((Metric.diam X)⁻¹ • x),?_⟩
  intro x hx y hy he hne
  have hd := Metric.dist_le_diam_of_mem hX.isBounded hx hy
  refine hd.lt_of_ne fun eq => hc _ _ he ?_
  have hp : 0 < Metric.diam X := (dist_pos.mpr hne).trans_le hd
  rw [dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos hp, eq, inv_mul_cancel₀ hp.ne']

theorem borsuk_minimum (n : ℕ) : borsukColorable n (finiteBorsukNumber n) :=
  Nat.sInf_mem (s := {k | borsukColorable n k}) ⟨unitNumber n,borsuk_of_unit (unit_minimum n)⟩

theorem sphere_of_unit (h : unitColorable n k) : sphereColorable n k := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun x => c ((√2)⁻¹ • (x : E n)),?_⟩
  intro x y he hz
  apply hc _ _ he
  have hn (z : S n) : ‖(z:E n)‖ = 1 := mem_sphere_zero_iff_norm.mp z.prop
  have hd : dist (x:E n) (y:E n) = √2 := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num),dist_eq_norm,norm_sub_sq_real,hn x,hn y,hz]
    norm_num
  rw [dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), hd,
    inv_mul_cancel₀ (by positivity)]

theorem sphere_minimum (n : ℕ) : sphereColorable n (sphereNumber n) :=
  Nat.sInf_mem (s := {k | sphereColorable n k}) ⟨unitNumber n,sphere_of_unit (unit_minimum n)⟩

theorem sphere_le_unit (n : ℕ) : sphereNumber n ≤ unitNumber n :=
  Nat.sInf_le (s := {k | sphereColorable n k}) (sphere_of_unit (unit_minimum n))

end FiniteBorsuk.RealSharp
end

/-!
# The traceless projector reduction in every dimension

We count the slots of the upper triangle by exchanging the two strict
triangles. The distance identity applies to arbitrary unit vectors.
Compactness lets us invoke a finite partition only on a finite image.
-/

noncomputable section
open Set Module
open scoped Classical

namespace FiniteBorsuk.RealSharp

def projectorDimension (n : ℕ) := n * (n+1) / 2 - 1

namespace Projection
variable {n : ℕ} [NeZero n]

abbrev PairIdx (n : ℕ) := Fin n × Fin n
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (PairIdx n)

/-- Matrices with the Euclidean norm on all matrix entries. -/
def tracelessSymmetric (n : ℕ) : Submodule ℝ (Mat n) where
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
abbrev Slots (n : ℕ) [NeZero n] := {p : PairIdx n // p.1 ≤ p.2 ∧ p ≠ (0,0)}

private def readSlots : tracelessSymmetric n →ₗ[ℝ] (Slots n → ℝ) where
  toFun A p := A.val p.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem readSlots_injective : Function.Injective (readSlots (n := n)) := by
  intro A B h
  have upper (i j : Fin n) (hij : i ≤ j) (hne : (i,j) ≠ (0,0)) :
      A.val (i,j) = B.val (i,j) :=
    congrFun h (⟨(i,j), hij, hne⟩ : Slots n)
  have head : A.val (0,0) = B.val (0,0) := by
    have hsum : ∑ i ∈ Finset.univ.erase (0 : Fin n), A.val (i,i) =
        ∑ i ∈ Finset.univ.erase (0 : Fin n), B.val (i,i) := by
      refine Finset.sum_congr rfl fun i hi => upper i i le_rfl ?_
      exact fun e => (Finset.mem_erase.mp hi).1 (congrArg Prod.fst e)
    have ha := A.property.2
    have hb := B.property.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin n)), hsum] at ha
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin n))] at hb
    exact add_left_cancel (ha.trans hb.symm)
  apply Subtype.ext
  ext ⟨i,j⟩
  by_cases hz : (i,j) = (0,0)
  · exact hz.symm ▸ head
  rcases le_total i j with hij | hji
  · exact upper i j hij hz
  · rw [A.property.1 i j, B.property.1 i j]
    exact upper j i hji (fun h' => hz (congrArg Prod.swap h'))


private theorem count_slots : Fintype.card (Slots n) = projectorDimension n := by
  let U := (Finset.univ : Finset (PairIdx n)).filter fun p => p.1 ≤ p.2
  have e : (Finset.univ.filter (fun p : PairIdx n => ¬ p.1 ≤ p.2)).card = n.choose 2 := by
    let V := (Finset.univ (α := Fin n) ×ˢ Finset.univ (α := Fin n)).filter fun p => p.1 < p.2
    have h : (Finset.univ.filter (fun p : PairIdx n => ¬ p.1 ≤ p.2)).card = V.card :=
      Finset.card_equiv (Equiv.prodComm _ _) (by simp [V])
    apply h.trans
    unfold V
    rw [Finset.card_product_filter_lt,Finset.card_univ,Fintype.card_fin]
  have hs : U.card + n.choose 2 = n*n := by
    rw [← e, Finset.card_filter_add_card_filter_not]
    simp [PairIdx]
  have hu : (Finset.univ.filter (fun p : PairIdx n => p.1 ≤ p.2 ∧ p ≠ (0,0))) =
      U.erase (0,0) := by
    ext p
    simp [U, and_comm]
  unfold Slots
  rw [Fintype.card_subtype,hu, Finset.card_erase_of_mem (show (0,0) ∈ U by simp [U])]
  have hnn : n ≤ n*n := Nat.le_mul_of_pos_right n (NeZero.pos n)
  have heven := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)
  rw [Nat.mul_sub, Nat.mul_one] at heven
  rw [Nat.choose_two_right, Nat.mul_sub, Nat.mul_one] at hs
  unfold projectorDimension
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem dim_le : finrank ℝ (tracelessSymmetric n) ≤ projectorDimension n :=
  (LinearMap.finrank_le_finrank_of_injective (readSlots_injective (n := n))).trans_eq
    ((Module.finrank_fintype_fun_eq_card ℝ).trans count_slots)

def embed {d : ℕ} (hd : projectorDimension n ≤ d) :
    tracelessSymmetric n →ₗᵢ[ℝ] E d := by
  classical
  let e := Fin.castLEEmb (dim_le.trans hd)
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp e e.injective
  let T := Finset.univ (α := Fin (finrank ℝ (tracelessSymmetric n)))
  let h : Fin (finrank ℝ (tracelessSymmetric n)) ≃ ↥T := Fintype.equivOfCardEq (by simp [T])
  let f := (stdOrthonormalBasis ℝ (tracelessSymmetric n)).equiv (OrthonormalBasis.span b T) h
  exact (Submodule.subtypeₗᵢ _).comp f.toLinearIsometry

def outer (x : S n) (p : PairIdx n) : ℝ := x.val p.1 * x.val p.2

def projector (x : S n) : Mat n :=
  WithLp.toLp 2 fun p => outer x p - if p.1 = p.2 then 1 / (n:ℝ) else 0

theorem projector_mem (x : S n) : projector x ∈ tracelessSymmetric n := by
  constructor
  · intro i j
    simp only [projector, PiLp.toLp_apply, outer, mul_comm (x.val i) (x.val j), eq_comm (a := i)]
  · simp only [projector, PiLp.toLp_apply, outer, ite_true, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp only [← sq, ← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.prop,
      one_pow,one_div,mul_inv_cancel₀ hn,sub_self]

private theorem outer_pairing (x y : S n) :
    ∑ p, outer x p * outer y p = inner ℝ (x:E n) (y:E n) ^ 2 := by
  simp only [outer,PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem projector_dist_sq (x y : S n) :
    dist (projector x) (projector y) ^ 2 = 2 - 2 * inner ℝ (x:E n) (y:E n) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ p, (outer x p * outer x p + outer y p * outer y p -
          2 * (outer x p * outer y p)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [PiLp.sub_apply, projector]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        outer_pairing, outer_pairing, outer_pairing, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp x.prop,mem_sphere_zero_iff_norm.mp y.prop]
      ring

variable {d : ℕ} (hd : projectorDimension n ≤ d)

def point (x : S n) : E d := embed hd ⟨projector x, projector_mem x⟩

theorem point_dist_sq (x y : S n) :
    dist (point hd x) (point hd y) ^ 2 = 2 - 2 * inner ℝ (x:E n) (y:E n) ^ 2 := by
  unfold point
  rw [(embed hd).isometry.dist_eq]
  exact projector_dist_sq x y

theorem point_dist_le (x y : S n) :
    dist (point hd x) (point hd y) ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt dist_nonneg (by norm_num), point_dist_sq]
  exact sub_le_self _ (by positivity)

theorem point_dist_eq (x y : S n) (h : inner ℝ (x:E n) (y:E n) = 0) :
    dist (point hd x) (point hd y) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [point_dist_sq, Real.sq_sqrt (by norm_num), h]
  simp

end Projection

open Projection

theorem sphere_of_borsuk {n d k : ℕ} [NeZero n] (hd : projectorDimension n ≤ d)
    (h : borsukColorable d k) : sphereColorable n k := by
  apply sphere_by_finite
  intro V
  let X : Set (E d) := point hd '' (V : Set (S n))
  obtain ⟨c,hc⟩ := h X (V.finite_toSet.image _)
  have hu : Metric.diam X ≤ Real.sqrt 2 := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    exact point_dist_le hd x y
  refine ⟨c ∘ point hd, ?_⟩
  intro x hx y hy he hz
  have hdxy := point_dist_eq hd x y hz
  have hne : point hd x ≠ point hd y := dist_pos.mp (by rw [hdxy]; positivity)
  exact (hc _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he hne).not_ge (hu.trans_eq hdxy.symm)

theorem sphere_le_borsuk {n d : ℕ} [NeZero n] (hd : projectorDimension n ≤ d) :
    sphereNumber n ≤ finiteBorsukNumber d :=
  Nat.sInf_le (s := {k | sphereColorable n k}) (sphere_of_borsuk hd (borsuk_minimum d))

end FiniteBorsuk.RealSharp
end
