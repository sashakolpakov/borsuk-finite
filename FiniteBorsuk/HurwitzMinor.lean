module

public import FiniteBorsuk.HurwitzOccupancy
public import FiniteBorsuk.HurwitzSampling
public import FiniteBorsuk.HurwitzFrequency
public import FiniteBorsuk.HurwitzChart

/-!
# Quaternionic minor arcs

The real frequency variables are identified with a quaternion via the
standard linear isometry. The bound holds uniformly for *arbitrary*
bounded coefficients in a Lipschitz box, with no regularity of the support.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz
open Sampling Real
open scoped Quaternion RealInnerProductSpace

variable {s : Finset ℤ} {N n : ℕ} {a b β : ℍ}

def latticePoint (x : Fin 4 → s) : ℍ :=
  ⟨(x 0 : ℤ),(x 1 : ℤ),(x 2 : ℤ),(x 3 : ℤ)⟩

theorem latticePoint_mem (x : Fin 4 → s) : latticePoint x ∈ L :=
  ⟨x 0,x 1,x 2,x 3,rfl⟩

lemma entries_latticePoint (x : Fin 4 → s) (i : Fin 4) :
    entries (latticePoint x) i = (x i : ℤ) := by fin_cases i <;> rfl

lemma latticePoint_injective : Function.Injective (latticePoint (s := s)) := by
  intro x y h
  ext i
  have he := congrArg (fun w => entries w i) h
  simp only [entries_latticePoint] at he
  exact_mod_cast he

def vector (x : Fin n → Fin 4 → s) (i : Fin n) := latticePoint (x i)

def latticePhase (θ : ℍ) (x y : Fin n → Fin 4 → s) : ℂ :=
  Complex.exp (2 * (π:ℂ) * Complex.I * ⟪θ, Chart.form (vector x) (vector y)⟫)

private lemma entries_inner (x y : ℍ) : ⟪x,y⟫ = ∑ i, entries x i * entries y i := by
  rw [Fin.sum_univ_four, Quaternion.inner_def,Quaternion.re_mul]
  simp [entries]

def blockKernel (θ : ℍ) (x y : Fin 4 → s) : ℂ :=
  ∏ j, wave (y j) (entries (torusRep (latticePoint x * θ)) j)

theorem latticePhase_product (θ : ℍ) (x y : Fin n → Fin 4 → s) :
    latticePhase θ x y = ∏ i, blockKernel θ (x i) (y i) := by
  rw [latticePhase, Chart.form, inner_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [phase,entries_inner,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [vector,vector,entries_latticePoint,entries_torusRep,wave,AddCircle.coe_fract,
    fourier_coe_apply]
  push_cast
  congr 1
  ring

/-- Constant for the one-coordinate squared operator norm. -/
def blockConstant : ℝ := (14400 * (2 + (2*π)^2))^4

private theorem one_block (hN : 0 < N) (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hr : Reduced a b) (hsize : ‖a‖ ≤ 2*N) (herr : ‖β‖ * N * ‖a‖ ≤ 2)
    (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N) (u : (Fin 4 → s) → ℂ) :
    scaleHeight N a β ^ 4 * (∑ x, ‖∑ y, u y * blockKernel (a⁻¹*b+β) x y‖^2) ≤
      (blockConstant * (N:ℝ)^8) * ∑ y, ‖u y‖^2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh := scaleHeight_pos ha₀ N β
  let z (x : Fin 4 → s) := torusRep (latticePoint x * (a⁻¹*b+β))
  let p (x) := entries (z x)
  let tag (x) (i : Fin 4) := ⌊(N:ℝ)*p x i⌋₊
  have hlt (x) (_ : x ∈ Finset.univ) (i) : tag x i < N := by
    apply (Nat.floor_lt' (by omega)).mpr
    unfold p z
    rw [entries_torusRep]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hn
  have hloc (x) (_ : x ∈ Finset.univ) (i) :
      p x i ∈ Set.Icc ((tag x i : ℝ)/N) (((tag x i : ℝ)+1)/N) := by
    have h : 0 ≤ p x i := by unfold p z; rw [entries_torusRep]; exact Int.fract_nonneg _
    rw [Set.mem_Icc,div_le_iff₀ hn,le_div_iff₀ hn,mul_comm (p x i)]
    exact ⟨Nat.floor_le (mul_nonneg hn.le h),(Nat.lt_floor_add_one _).le⟩
  have hc (r) : ((Finset.univ.filter fun x => tag x = r).card : ℝ) ≤
      (14400 * N / scaleHeight N a β)^4 := by
    apply cell_count hN ha hb ha₀ hr hsize herr _ latticePoint latticePoint_injective
      (fun _ _ => latticePoint_mem _) (fun x _ => norm_bound hn.le (fun i => by
        rw [entries_latticePoint]; exact hs _ (x i).property))
    intro x hx y hy
    have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    change ‖z x - z y‖ * N ≤ 2
    rw [← le_div_iff₀ hn, show 2 / (N:ℝ) = 2 * (1/N) by ring]
    refine norm_bound (by positivity) fun i => ?_
    rw [entries_sub,abs_le]
    have hx' := hloc x (Finset.mem_univ _) i
    have hy' := hloc y (Finset.mem_univ _) i
    rw [he] at hx'
    change -(1/(N:ℝ)) ≤ p x i - p y i ∧ p x i - p y i ≤ 1/(N:ℝ)
    rw [add_div] at hx' hy'
    constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]
  have h := grid_sampling hN hs (by positivity) 4 Finset.univ p tag hlt hloc hc u
  apply le_trans (mul_le_mul_of_nonneg_left h (pow_nonneg hh.le 4))
  unfold blockConstant
  apply le_of_eq
  field_simp

/-- Tensor product estimate for quaternionic blocks, including arbitrary
coefficient vectors. This is the squared operator norm. -/
theorem lattice_operator (hN : 0 < N) (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hr : Reduced a b) (hsize : ‖a‖ ≤ 2*N) (herr : ‖β‖ * N * ‖a‖ ≤ 2)
    (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N) (u : (Fin n → Fin 4 → s) → ℂ) :
    scaleHeight N a β ^ (4*n) *
      (∑ x, ‖∑ y, u y * latticePhase (a⁻¹*b+β) x y‖^2) ≤
      (blockConstant * (N:ℝ)^8)^n * ∑ y, ‖u y‖^2 := by
  rw [pow_mul]
  simp_rw [latticePhase_product]
  exact tensor (pow_nonneg (scaleHeight_pos ha₀ N β).le 4)
    (by unfold blockConstant; positivity) (blockKernel (a⁻¹*b+β))
    (one_block hN ha hb ha₀ hr hsize herr hs) n u

theorem lattice_bilinear (hN : 0 < N) (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hr : Reduced a b) (hsize : ‖a‖ ≤ 2*N) (herr : ‖β‖ * N * ‖a‖ ≤ 2)
    (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N) (v u : (Fin n → Fin 4 → s) → ℂ) :
    scaleHeight N a β ^ (4*n) *
      ‖∑ x, ∑ y, v x * u y * latticePhase (a⁻¹*b+β) x y‖^2 ≤
      (blockConstant * (N:ℝ)^8)^n * (∑ x, ‖v x‖^2) * ∑ y, ‖u y‖^2 := by
  have hh := scaleHeight_pos ha₀ N β
  let w (x) := ∑ y, u y * latticePhase (a⁻¹*b+β) x y
  have h : ‖∑ x, v x * w x‖^2 ≤ (∑ x, ‖v x‖^2) * ∑ x, ‖w x‖^2 := by
    apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v x‖)
      (fun x => ‖w x‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun x => v x * w x)
  have he : (∑ x, ∑ y, v x * u y * latticePhase (a⁻¹*b+β) x y) = ∑ x, v x * w x := by
    simp only [w,Finset.mul_sum,mul_assoc]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_left_comm, mul_comm (_ ^ n) (∑ x, ‖v x‖^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (lattice_operator hN ha hb ha₀ hr hsize herr hs u)
    (by positivity)

private lemma lattice_l2 (hN : 0 < N) (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N)
    {B : ℝ} (u : (Fin n → Fin 4 → s) → ℂ) (hu : ∀ y, ‖u y‖ ≤ B) :
    (∑ y, ‖u y‖^2) ≤ ((3 * (N:ℝ))^4)^n * B^2 := by
  have hk : (s.card:ℝ) ≤ 3*N := by
    simpa only [show (2:ℝ)*1+1=3 by norm_num] using
      (card_box zero_le_one hN (S := s) (fun i hi => by rw [one_mul]; exact hs i hi))
  apply le_trans (Finset.sum_le_card_nsmul _ _ (B^2)
    (fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hu y) _))
  simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk _) _) (sq_nonneg _)

def boxSum (N : ℕ) (v u : (Fin n → Fin 4 → s) → ℂ) (θ : ℍ) : ℂ :=
  (∑ x, ∑ y, v x * u y * latticePhase θ x y) / (N:ℂ)^(8*n)

def minorConstant (n : ℕ) (B : ℝ) := (blockConstant * 3^8)^n * B^4

theorem lattice_normalized (hN : 0 < N) (ha : a ∈ O) (hb : b ∈ O) (ha₀ : a ≠ 0)
    (hr : Reduced a b) (hsize : ‖a‖ ≤ 2*N) (herr : ‖β‖ * N * ‖a‖ ≤ 2)
    (hs : ∀ i ∈ s, |(i:ℝ)| ≤ N) {B : ℝ} (v u : (Fin n → Fin 4 → s) → ℂ)
    (hv : ∀ x, ‖v x‖ ≤ B) (hu : ∀ y, ‖u y‖ ≤ B) :
    scaleHeight N a β ^ (4*n) * ‖boxSum N v u (a⁻¹*b+β)‖^2 ≤ minorConstant n B := by
  have hb' : 0 ≤ blockConstant := by unfold blockConstant; positivity
  rw [boxSum,norm_div,norm_pow,Complex.norm_natCast,div_pow,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (lattice_bilinear hN ha hb ha₀ hr hsize herr hs v u)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (lattice_l2 hN hs v hv) (by positivity))
    (lattice_l2 hN hs u hu) (by positivity) (by positivity))
  apply le_of_eq
  rw [minorConstant,pow_mul]
  simp only [mul_pow,← pow_mul]
  ring

/-- Uniform bound by the integrable function of the quaternionic rational
frequency and the rescaled displacement. -/
theorem lattice_minor_arc (hN : 0 < N) (i : Frequency) (t : Arch)
    (hsize : ‖frequencies.a i‖ ≤ 2*N) (herr : ‖β‖ * N * ‖frequencies.a i‖ ≤ 2)
    (ht : ‖t‖ = (N:ℝ)^2 * ‖β‖) (hs : ∀ k ∈ s, |(k:ℝ)| ≤ N)
    {B : ℝ} (v u : (Fin n → Fin 4 → s) → ℂ) (hv : ∀ x, ‖v x‖ ≤ B) (hu : ∀ y, ‖u y‖ ≤ B) :
    ‖boxSum N v u ((frequencies.a i)⁻¹ * frequencies.b i + β)‖ ≤
      frequencies.minorArcBound (Real.sqrt (minorConstant n B)) n (i,t) := by
  have hh := scaleHeight_pos (frequencies.nonzero i) N β
  have h := lattice_normalized hN (frequencies.integral_a i) (frequencies.integral_b i)
    (frequencies.nonzero i) (frequencies_reduced i) hsize herr hs v u hv hu
  rw [Family.minorArcBound,← div_eq_mul_inv]
  simp only [ht]
  apply (le_div_iff₀ (pow_pos hh _)).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← pow_mul, mul_comm,show 2*n*2 = 4*n by omega]
  exact h

end FiniteBorsuk.Hurwitz
