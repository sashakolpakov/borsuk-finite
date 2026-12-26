module

public import FiniteBorsuk.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear tests of a matrix with independent standard normal entries

The product measure is taken first along rows, then over the rows.
Both the real exponential integral and its imaginary counterpart
factor into scalar Gaussian integrals. Conditioning on the first matrix
leaves the linear test with coefficient matrix TᵀX.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix

namespace FiniteBorsuk.MatrixModel.Gauss

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace Y]

private theorem product_mgf (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ι → Y → ℝ) (s : ι → ℝ)
    (hs : ∀ i, Integrable (fun y => exp (L i y)) μ ∧
      (∫ y, exp (L i y) ∂μ) = exp (s i / 2)) :
    Integrable (fun y : ι → Y => exp (∑ i, L i (y i))) (Measure.pi fun _ => μ) ∧
      (∫ y : ι → Y, exp (∑ i, L i (y i)) ∂Measure.pi fun _ => μ) =
        exp ((∑ i, s i) / 2) := by
  simp_rw [Real.exp_sum]
  refine ⟨Integrable.fintype_prod (f := fun i y => exp (L i y)) (fun i => (hs i).1),?_⟩
  rw [integral_fintype_prod_eq_prod (fun i y => exp (L i y))]
  simp_rw [fun i => (hs i).2]
  rw [← Real.exp_sum,← Finset.sum_div]

private theorem product_char (μ : Measure Y) [IsProbabilityMeasure μ]
    (L : ι → Y → ℝ) (s : ι → ℝ)
    (hs : ∀ i, (∫ y, Complex.exp ((L i y : ℂ) * Complex.I) ∂μ) =
      (exp (-(s i)/2) : ℂ)) :
    (∫ y : ι → Y, Complex.exp (((∑ i, L i (y i) : ℝ) : ℂ) * Complex.I)
      ∂Measure.pi fun _ => μ) = (exp (-(∑ i, s i) / 2) : ℂ) := by
  simp_rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i y => Complex.exp ((L i y : ℂ) * Complex.I))]
  simp_rw [hs]
  rw [← Complex.ofReal_prod,← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]

/-- Independent real N(0,1) coordinates. -/
def iid (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance iid_probability : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance

theorem iid_mgf (c : ι → ℝ) :
    Integrable (fun y => exp (∑ i, c i * y i)) (iid ι) ∧
    (∫ y, exp (∑ i, c i * y i) ∂iid ι) = exp ((∑ i, c i ^ 2) / 2) := by
  refine product_mgf (gaussianReal 0 1) (fun i y => c i * y) (fun i => c i ^ 2)
    (fun i => ⟨integrable_exp_mul_gaussianReal (c i),?_⟩)
  have he := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (c i)
  simpa only [mgf,zero_mul,NNReal.coe_one,one_mul,zero_add] using he

theorem iid_char (c : ι → ℝ) :
    (∫ y, Complex.exp (((∑ i, c i * y i : ℝ) : ℂ) * Complex.I) ∂iid ι) =
      (exp (-(∑ i, c i ^ 2) / 2) : ℂ) := by
  refine product_char (gaussianReal 0 1) (fun i y => c i * y) (fun i => c i ^ 2) ?_
  intro i
  have he := charFun_gaussianReal (μ := 0) (v := 1) (c i)
  rw [charFun_apply_real] at he
  simpa [Complex.ofReal_exp,neg_div] using he

variable {k ℓ : ℕ}

/-- Independent standard normal entries in a k by ℓ matrix. -/
def standard (k ℓ : ℕ) : Measure (Mat k ℓ) :=
  Measure.pi fun _ : Fin k => iid (Fin ℓ)

instance standard_probability : IsProbabilityMeasure (standard k ℓ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin k => iid (Fin ℓ)))

theorem standard_mgf (C : Mat k ℓ) :
    Integrable (fun y => exp (∑ i, ∑ a, C i a * y i a)) (standard k ℓ) ∧
    (∫ y, exp (∑ i, ∑ a, C i a * y i a) ∂standard k ℓ) =
      exp ((∑ i, ∑ a, C i a ^ 2) / 2) :=
  product_mgf (iid (Fin ℓ)) (fun i y => ∑ a, C i a * y a)
    (fun i => ∑ a, C i a ^ 2) (fun i => iid_mgf (C i))

theorem standard_char (C : Mat k ℓ) :
    (∫ y, Complex.exp (((∑ i, ∑ a, C i a * y i a : ℝ) : ℂ) * Complex.I)
      ∂standard k ℓ) = (exp (-(∑ i, ∑ a, C i a ^ 2) / 2) : ℂ) :=
  product_char (iid (Fin ℓ)) (fun i y => ∑ a, C i a * y a)
    (fun i => ∑ a, C i a ^ 2) (fun i => iid_char (C i))

theorem pairing_linear (T : Mat k k) (x y : Mat k ℓ) :
    pairing T x y = ∑ i, ∑ a, (Tᵀ * x) i a * y i a := by
  simp_rw [pairing,dotProduct_mulVec]
  simp only [vecMul,dotProduct,transpose_apply,mul_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem standard_pair_mgf (T : Mat k k) (x : Mat k ℓ) :
    Integrable (fun y => exp (pairing T x y)) (standard k ℓ) ∧
    (∫ y, exp (pairing T x y) ∂standard k ℓ) =
      exp ((∑ i, ∑ a, (Tᵀ * x) i a ^ 2) / 2) := by
  simp_rw [pairing_linear]
  exact standard_mgf _

theorem standard_pair_char (T : Mat k k) (x : Mat k ℓ) :
    (∫ y, Complex.exp ((pairing T x y : ℂ) * Complex.I) ∂standard k ℓ) =
      (exp (-(∑ i, ∑ a, (Tᵀ * x) i a ^ 2) / 2) : ℂ) := by
  simp_rw [pairing_linear]
  exact standard_char _

end FiniteBorsuk.MatrixModel.Gauss
