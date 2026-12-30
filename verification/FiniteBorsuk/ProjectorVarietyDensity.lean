module

public import FiniteBorsuk.ProjectorVarietyChart
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Density of both principal opens in the rational chart

This uses the polynomial-functions criterion for Zariski density.
On the parameter side, no nonzero polynomial vanishes on the open
domain of the chart. On the matrix side, any polynomial identity on
that chart holds on all solutions. In both directions the claims hold
over every field of characteristic zero.
-/
@[expose] public noncomputable section
open MvPolynomial
namespace FiniteBorsuk.ProjectorVariety

variable {K : Type*} [Field K]

private theorem vanish_on_open [Infinite K] {ι : Type*}
    {g f : MvPolynomial ι K} {v : ι → K} (h : eval v g ≠ 0)
    (e : ∀ x : ι → K, eval x g ≠ 0 → eval x f = 0) : f = 0 := by
  have h₀ : g ≠ 0 := fun u => h (u ▸ map_zero _)
  have p : g*f = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero]
    by_cases hx : eval x g = 0
    · exact mul_eq_zero_of_left hx _
    · exact mul_eq_zero_of_right _ (e x hx)
  exact (mul_eq_zero.mp p).resolve_left h₀

/-- The entries are the 81 affine coordinates on the matrix space. -/
def entries (A : Mat K) (ij : Fin 9 × Fin 9) := A ij.1 ij.2

private def normPoly (K : Type*) [Field K] : MvPolynomial (Fin 9) K :=
  ∑ j, X j * X j

private theorem eval_normPoly (x : V K) : eval x (normPoly K) = Q x := by
  simp only [normPoly,map_sum,map_mul,eval_X,Q,dotProduct]

/-- Substitution of the homogeneous projector formula followed by
clearing a common power of the denominator. -/
theorem clear_Q (f : MvPolynomial (Fin 9 × Fin 9) K) :
    ∃ n : ℕ, ∃ g : MvPolynomial (Fin 9) K, ∀ x : V K, Q x ≠ 0 →
      eval x g = Q x^n * eval (entries (projector x)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      exact ⟨0, C a, fun x _ => by rw [eval_C,eval_C,pow_zero,one_mul]⟩
  | add p q hp hq =>
      obtain ⟨a,g,hg⟩ := hp
      obtain ⟨b,h,hh⟩ := hq
      refine ⟨a+b,(normPoly K)^b*g + (normPoly K)^a*h,fun x hx => ?_⟩
      rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,eval_normPoly,hg x hx,hh x hx,pow_add]
      ring
  | mul_X p j hp =>
      obtain ⟨a,g,hg⟩ := hp
      refine ⟨a+1,g*(X j.1 * X j.2),fun x hx => ?_⟩
      rw [map_mul,map_mul,map_mul,eval_X,eval_X,eval_X,hg x hx,pow_succ,entries,entry]
      field_simp

variable [CharZero K]

theorem parameter_dense (f : MvPolynomial (Fin 8) K)
    (h : ∀ u : openParam K, eval u.val f = 0) : f = 0 := by
  let g : MvPolynomial (Fin 8) K := 1 + ∑ j, X j * X j
  have e (u : Param K) : eval u g = denominator u := by
    simp only [g,map_add,map_one,map_sum,map_mul,eval_X,denominator]
  refine vanish_on_open (g:=g) (v:=(0 : Param K)) ?_ ?_
  · rw [e]
    simp [denominator]
  exact fun x hx => h ⟨x,(e x).symm.trans_ne hx⟩

theorem chart_dense (i : Fin 9) (f : MvPolynomial (Fin 9 × Fin 9) K)
    (h : ∀ u : openParam K, eval (entries (chart K i u).val.val) f = 0)
    (P : Y K) : eval (entries P.val) f = 0 := by
  obtain ⟨a,g,e⟩ := clear_Q f
  let b : MvPolynomial (Fin 9) K := normPoly K * X i
  have eb (x : V K) : eval x b = Q x * x i := by
    rw [show b = normPoly K * X i from rfl,map_mul,eval_normPoly,eval_X]
  have h₀ : eval (representative i (0 : Param K)) b ≠ 0 := by
    rw [eb,q_chart,pivot]
    simp [denominator]
  have hg : g = 0 := by
    apply vanish_on_open h₀
    intro x hx
    rw [eb] at hx
    have hq : Q x ≠ 0 := left_ne_zero_of_mul hx
    have hi : x i ≠ 0 := right_ne_zero_of_mul hx
    have ht : (ofVector x hq).val i i ≠ 0 := div_ne_zero (mul_ne_zero hi hi) hq
    let A : openY K i := ⟨ofVector x hq,ht⟩
    obtain ⟨u,hu⟩ := (chart K i).surjective A
    have h' := h u
    rw [hu] at h'
    change eval (entries (projector x)) f = 0 at h'
    rw [e x hq,h',mul_zero]
  let x := (imageLine P).rep
  have hx : Q x ≠ 0 := image_anisotropic P (rep_mem P) (imageLine P).rep_nonzero
  have he := e x hx
  unfold x at he
  rw [hg,map_zero,recover P (rep_mem P) (imageLine P).rep_nonzero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx)

end FiniteBorsuk.ProjectorVariety
