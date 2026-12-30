import FiniteBorsuk.HeightArcTensor

/-!
Two uses of Cauchy–Schwarz with real weights. The integral version
only needs integrability of the given majorant and of the original
kernel. It also covers zero mass and zero squared norm.
-/
noncomputable section
open MeasureTheory Filter Set
namespace FiniteBorsuk.Height

theorem sq_from_linear {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*b ≤ a*t^2 + c) :
    b^2 ≤ a*c := by
  have e := h (b/a) (div_nonneg hb ha.le)
  field_simp at e
  nlinarith only [e]

theorem pair_ineq {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : b^2 ≤ a*c) : 2*t*b ≤ a*t^2 + c := by
  rcases ha.eq_or_lt with eq | pos
  · rw [← eq,zero_mul] at h
    have hb : b = 0 := by nlinarith only [h]
    simp [← eq,hb,hc]
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [h,sq_nonneg (a*t-b)]

theorem square_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} {u v : X → ℝ} (iF : Integrable F μ) (iu : Integrable u μ)
    (iv : Integrable v μ) (hu : ∀ z, 0 ≤ u z) (hv : ∀ z, 0 ≤ v z)
    (q : ∀ z, ‖F z‖^2 ≤ u z * v z) {a : ℝ} (ha : 0 < a) (le : (∫ z, u z ∂μ) ≤ a) :
    ‖∫ z, F z ∂μ‖^2 ≤ a * (∫ z, v z ∂μ) := by
  refine sq_from_linear ha (norm_nonneg _) fun t ht => ?_
  have h := integral_mono (iF.norm.const_mul (2*t)) ((iu.mul_const (t^2)).add iv)
    (fun z => pair_ineq (t := t) (hu z) (hv z) (q z))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (iu.mul_const (t^2)) iv,integral_mul_const] at h
  exact le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
    (h.trans (add_le_add (mul_le_mul_of_nonneg_right le (sq_nonneg t)) le_rfl))

variable {ι κ : Type*}

def cross (S : Finset ι) (T : Finset κ) (K : ι → κ → ℂ) (f : ι → ℝ) (g : κ → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ T, K i j * ((f i*g j : ℝ) : ℂ)

def operator (S : Finset ι) (T : Finset κ) (K : ι → κ → ℂ) (d c : ℝ) :=
  ∀ f : κ → ℂ, d * (∑ i ∈ S, ‖∑ j ∈ T, f j * K i j‖^2) ≤ c^2 * ∑ j ∈ T, ‖f j‖^2

theorem cross_sq {S : Finset ι} {T : Finset κ} {K : ι → κ → ℂ} {d c : ℝ}
    {f : ι → ℝ} {g : κ → ℝ} (hd : 0 ≤ d) (hK : operator S T K d c)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (hg : ∀ j, g j ∈ Icc (0:ℝ) 1) :
    d * ‖cross S T K f g‖^2 ≤ c^2 * (∑ i ∈ S, f i) * ∑ j ∈ T, g j := by
  let k := fun i => ∑ j ∈ T, (g j:ℂ) * K i j
  have eq : cross S T K f g = ∑ i ∈ S, (f i:ℂ) * k i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]; ring
  have h₁ : ‖cross S T K f g‖ ≤ ∑ i ∈ S, f i * ‖k i‖ := by
    rw [eq]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf i).1])
  have h₂ : d * (∑ i ∈ S, ‖k i‖^2) ≤ c^2 * ∑ j ∈ T, g j := by
    refine (hK (fun j => (g j:ℂ))).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
    exact mul_le_of_le_one_left (hg j).1 (hg j).2
  have h₃ : ∑ i ∈ S, f i ^ 2 ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_of_le_one_left (hf i).1 (hf i).2
  refine le_trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq S f (fun i => ‖k i‖))) hd) ?_
  rw [mul_left_comm, mul_right_comm (c^2)]
  exact (mul_le_mul h₃ h₂ (by positivity) (Finset.sum_nonneg fun i _ => (hf i).1)).trans_eq
    (mul_comm _ _)

end FiniteBorsuk.Height
