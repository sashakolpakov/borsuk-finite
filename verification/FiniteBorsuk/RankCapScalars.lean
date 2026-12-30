module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NoncommRing

/-!
# Real coordinates for complex and quaternionic right lines

The scalar hypotheses isolate elementary identities in the two
associative division algebras. All linear maps below are real linear.
The displayed pairing H retains its full scalar value.
-/

@[expose] public noncomputable section
open Set WithLp Module
open scoped Quaternion RealInnerProductSpace

namespace FiniteBorsuk.RankCap

class Scalars (K : Type) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] where
  dim : finrank ℝ K = 2 ∨ finrank ℝ K = 4
  sq (a : K) : star a * a = ‖a‖^2 • (1 : K)
  re (a b : K) : ⟪(1:K),star a*b⟫ = ⟪a,b⟫
  cyclic (a b : K) : ⟪(1:K),a*b⟫ = ⟪(1:K),b*a⟫
  conj (a : K) : star a + a = (2*⟪(1:K),a⟫) • (1:K)

instance : Scalars Complex where
  dim := .inl Complex.finrank_real_complex
  sq a := by
    rw [Complex.real_smul, mul_one,Complex.ofReal_pow]
    exact Complex.conj_mul' a
  re a b := by simp [Complex.inner]; ring
  cyclic a b := by rw [mul_comm]
  conj a := by apply Complex.ext <;> simp [Complex.inner] ; ring

instance : Scalars ℍ where
  dim := .inr (Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans
    finrank_euclideanSpace_fin)
  sq a := by
    rw [Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,sq]
    ext <;> simp
  re a b := by simp [Quaternion.inner_def]; ring
  cyclic a b := by simp [Quaternion.inner_def]; ring
  conj a := by ext <;> simp [Quaternion.inner_def]; ring

abbrev V (K : Type) (n : ℕ) := PiLp 2 (fun _ : Fin n => K)

abbrev U (K : Type) [NormedDivisionRing K] (n : ℕ) := Metric.sphere (0 : V K n) 1

variable {K : Type} [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [Scalars K] {n : ℕ}

local notation "E" => V K n


omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] in
lemma star_scalar (a : K) (t : ℝ) : star (t • a) = t • star a := by
  rw [eq_sub_iff_add_eq.mpr (Scalars.conj (t • a)),eq_sub_iff_add_eq.mpr (Scalars.conj a),
    real_inner_smul_right,smul_sub,smul_smul,mul_left_comm]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] in
lemma star_product (a b : K) : a * star b + b * star a = (2*⟪a,b⟫) • (1:K) := by
  have eq := Scalars.conj (b * star a)
  rw [star_mul,star_star,Scalars.cyclic,Scalars.re] at eq
  exact eq

lemma sandwich (a b : K) : a * star b * a = (2*⟪a,b⟫) • a - ‖a‖^2 • b := by
  have eq := congrArg (fun u : K => u * a) (star_product a b)
  rw [add_mul,mul_assoc b,Scalars.sq,mul_smul_comm,mul_one,smul_mul_assoc,one_mul] at eq
  exact eq_sub_iff_add_eq.mpr eq

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [StarRing K] in
theorem dim [FiniteDimensional ℝ K] : finrank ℝ E = n * finrank ℝ K := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin n → K)).finrank_eq]
  simp [Module.finrank_pi_fintype]

def H (x y : E) : K := ∑ i, star (x i) * y i

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] in
lemma hreal (x y : E) : ⟪(1:K),H x y⟫ = ⟪x,y⟫ := by
  simp only [H,inner_sum,Scalars.re,PiLp.inner_apply]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] in
lemma H_self (x : E) : H x x = ‖x‖^2 • (1:K) := by
  simp only [H,Scalars.sq,←Finset.sum_smul,←real_inner_self_eq_norm_sq,PiLp.inner_apply]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma H_star (x y : E) : star (H x y) = H y x := by
  simp only [H,star_sum,star_mul,star_star]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma H_add (x y z : E) : H x (y+z) = H x y + H x z := by
  simp [H,mul_add,Finset.sum_add_distrib]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma H_sub (x y z : E) : H x (y-z) = H x y - H x z := by
  rw [eq_sub_iff_add_eq,← H_add,sub_add_cancel]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma sub_H (x y z : E) : H (x-y) z = H x z - H y z := by
  rw [← H_star,H_sub,star_sub,H_star,H_star]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma hplus (x y z : E) : H (x+y) z = H x z + H y z := by
  rw [← H_star,H_add,star_add,H_star,H_star]

omit [IsScalarTower ℝ K K] [Scalars K] in
lemma hs_right (a : ℝ) (x y : E) : H x (a • y) = a • H x y := by
  simp [H,mul_smul_comm,Finset.smul_sum]

omit [IsScalarTower ℝ K K] in
lemma hs_left (a : ℝ) (x y : E) : H (a • x) y = a • H x y := by
  rw [← H_star,hs_right,star_scalar,H_star]

def turn (q : K) : E →ₗ[ℝ] E where
  toFun x := toLp 2 fun i => x i * q
  map_add' x y := by ext i; simp [add_mul]
  map_smul' a x := by ext i; simp [smul_mul_assoc]

omit [Scalars K] [StarRing K] [SMulCommClass ℝ K K] in
lemma turn_apply (q : K) (x : E) (i : Fin n) : turn q x i = x i * q := rfl

omit [Scalars K] [SMulCommClass ℝ K K] in
lemma H_turn (q : K) (x y : E) : H x (turn q y) = H x y * q := by
  simp only [H,turn_apply,mul_assoc,Finset.sum_mul]

omit [Scalars K] [SMulCommClass ℝ K K] in
lemma turn_H (q : K) (x y : E) : H (turn q x) y = star q * H x y := by
  rw [← H_star,H_turn,star_mul,H_star]

omit [Scalars K] [StarRing K] [SMulCommClass ℝ K K] in
lemma turn_length (q : K) (x : E) : ‖turn q x‖^2 = ‖x‖^2 * ‖q‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq x,
    PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
  simp only [turn_apply,real_inner_self_eq_norm_sq,norm_mul,mul_pow]

omit [SMulCommClass ℝ K K] in
lemma inner_turn (x y : E) (q : K) : ⟪q,H x y⟫ = ⟪turn q x,y⟫ := by
  rw [←hreal,turn_H,Scalars.re]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [InnerProductSpace ℝ K] in
lemma continuous_pair [NormedStarGroup K] : Continuous (Function.uncurry (H (K:=K) (n:=n))) := by
  unfold Function.uncurry H
  apply continuous_finsetSum
  intro i _
  exact (((PiLp.continuous_apply 2 _ i).comp continuous_fst).star.mul
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd))

omit [SMulCommClass ℝ K K] in
theorem pairing_le (x y : E) : ‖H x y‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases h : H x y = 0
  · rw [h,norm_zero]
    positivity
  have ht := real_inner_le_norm (turn (H x y) x) y
  rw [←inner_turn,real_inner_self_eq_norm_sq,show ‖turn (H x y) x‖ = ‖x‖ * ‖H x y‖ by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [turn_length,mul_pow]] at ht
  exact (le_of_mul_le_mul_left (by nlinarith only [ht] :
    ‖H x y‖ * ‖H x y‖ ≤ ‖H x y‖ * (‖x‖ * ‖y‖)) (norm_pos_iff.mpr h))

end FiniteBorsuk.RankCap
