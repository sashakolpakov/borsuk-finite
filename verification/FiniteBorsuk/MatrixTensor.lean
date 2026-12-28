module

public import FiniteBorsuk.MatrixShift
public import FiniteBorsuk.Plancherel

/-!
# Tensor estimate for the second limit in the matrix transfer

Combine the finite arithmetic operator with the Euclidean Fourier
operator on the pivot row. The two functions may each depend jointly
on their row and their residue. We sum the squared norms of the
arithmetic transforms before applying Cauchy--Schwarz, preserving
both exponents of decay.
-/

@[expose] public noncomputable section
open Finset MeasureTheory Filter Real
open scoped RealInnerProductSpace ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Pivot

section Tensor

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem sq_lpNorm {f : X → ℂ} (hf : Measurable f) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat]
  rw [← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-- The scalar integral and the finite operator, both normalized by probability. -/
def tensorSum (Φ : X → X → ℂ) (K : ι → ι → ℂ) (u v : ι → X → ℂ) :=
  (∑ i, ∫ y, ∫ x, Φ x y * u i x * (∑ j, v j y * K i j) ∂μ ∂μ) /
    (Fintype.card ι : ℂ) ^ 2

theorem tensor_bound {Φ : X → X → ℂ} {K : ι → ι → ℂ} {C M Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hK : ∀ i j, ‖K i j‖ = 1)
    (hreal : ∀ f g : X → ℂ, MemLp f 2 μ → MemLp g 2 μ →
      ‖∫ y, ∫ x, Φ x y * f x * g y ∂μ ∂μ‖ ≤ C * lpNorm f 2 μ * lpNorm g 2 μ)
    (hop : ∀ a : ι → ℂ, Q * (∑ i, ‖∑ j, a j * K i j‖ ^ 2) ≤
      M * ((Fintype.card ι : ℝ) ^ 2 * ∑ j, ‖a j‖ ^ 2))
    (hM : 0 ≤ M) (u v : ι → X → ℂ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hu' : ∀ i x, ‖u i x‖ ≤ 1) (hv' : ∀ i x, ‖v i x‖ ≤ 1) :
    Q * ‖tensorSum μ Φ K u v‖ ^ 2 ≤ C ^ 2 * M := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; positivity
  let F (i : ι) (y : X) := ∑ j, v j y * K i j
  have hF (i : ι) : Measurable (F i) :=
    Finset.measurable_sum _ fun j _ => (hv j).mul measurable_const
  have hFb (i : ι) (y : X) : ‖F i y‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ j, ‖v j y * K i j‖ ≤ 1 := fun j => by
      rw [norm_mul, hK, mul_one]
      exact hv' _ _
    simpa [m] using sum_le_card_nsmul univ _ 1 (fun j _ => h j)
  have hs (i : ι) : Integrable (fun y => ‖F i y‖ ^ 2) μ := by
    refine Integrable.of_bound ((hF i).norm.pow_const _).aestronglyMeasurable (m ^ 2)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hFb i y) _
  have htot : Q * (∑ i, lpNorm (F i) 2 μ ^ 2) ≤ M * (m ^ 2 * m) := by
    simp_rw [sq_lpNorm μ (hF _)]
    rw [← integral_finsetSum _ (fun i _ => hs i), ← integral_const_mul]
    have hl (y : X) : Q * (∑ i, ‖F i y‖ ^ 2) ≤ M * (m ^ 2 * m) := by
      refine (hop (fun j => v j y)).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hM)
      simpa [m] using sum_le_card_nsmul univ (fun j => ‖v j y‖ ^ 2) 1
        (fun j _ => pow_le_one₀ (norm_nonneg _) (hv' _ _))
    have hi := (integrable_finsetSum univ (fun i _ => hs i)).const_mul Q
    simpa [Measure.real] using integral_mono hi (integrable_const _) hl
  let I (i : ι) := ∫ y, ∫ x, Φ x y * u i x * F i y ∂μ ∂μ
  have hI (i : ι) : ‖I i‖ ≤ C * lpNorm (F i) 2 μ := by
    have h₁ : MemLp (u i) 2 μ := MemLp.of_bound (hu i).aestronglyMeasurable 1
      (Eventually.of_forall (hu' i))
    have h₂ : MemLp (F i) 2 μ := MemLp.of_bound (hF i).aestronglyMeasurable m
      (Eventually.of_forall (hFb i))
    have hle : lpNorm (u i) 2 μ ≤ 1 := by
      refine (lpNorm_mono_real (memLp_const (1 : ℝ)) (hu' i)).trans_eq ?_
      simp [lpNorm_const (by norm_num : (2 : ℝ≥0∞) ≠ 0) (NeZero.ne μ)]
    exact (hreal _ _ h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hle) lpNorm_nonneg)
  have hsq : ‖∑ i, I i‖ ^ 2 ≤ (m * C ^ 2) * ∑ i, lpNorm (F i) 2 μ ^ 2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hI i)) 2)
    simpa [m] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => C)
      (fun i => lpNorm (F i) 2 μ)
  change Q * ‖(∑ i, I i) / (Fintype.card ι : ℂ)^2‖ ^ 2 ≤ _
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hsq hQ)
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left htot (by positivity))
  unfold m
  exact le_of_eq (by ring)

end Tensor

section Rows

variable {ℓ k h b D q : ℕ} {A : Equations k h}

abbrev Row (ℓ : ℕ) := EuclideanSpace ℝ (Fin ℓ)

def rowWave (t : ℝ) (x y : Row ℓ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t * ⟪x, y⟫)

def rowConstant (E : Set (Row ℓ)) :=
  max 1 (volume.real E)⁻¹ / (2 : ℝ) ^ (-(ℓ : ℝ) / 2)

theorem rowConstant_pos (E : Set (Row ℓ)) : 0 < rowConstant E := by
  have h := lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (volume.real E)⁻¹)
  unfold rowConstant
  positivity

variable {E : Set (Row ℓ)} {μ : Measure (Row ℓ)} [IsProbabilityMeasure μ]

/-- A pivot with |t| ≥ ρ gives the required decay in ρ. -/
theorem row_bound (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E)
    {t ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ |t|) (f g : Row ℓ → ℂ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ y, ∫ x, rowWave t x y * f x * g y ∂μ ∂μ‖ ≤
      rowConstant E * (1 + ρ) ^ (-(ℓ : ℝ) / 2) * lpNorm f 2 μ * lpNorm g 2 μ := by
  let e : ℝ := -(ℓ : ℝ) / 2
  let M := max 1 (volume.real E)⁻¹
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  have hs : 0 < (1 + ρ) / 2 := by positivity
  have hc : rowConstant E * (1 + ρ) ^ (-(ℓ : ℝ) / 2) = M * ((1 + ρ) / 2) ^ e := by
    change M / (2 : ℝ) ^ e * (1 + ρ) ^ e = _
    rw [Real.div_rpow (by positivity) (by positivity)]
    ring
  rw [hc]
  rcases le_or_gt |t| 1 with ht' | ht'
  · have hz : 1 ≤ ((1 + ρ) / 2) ^ e := by
      simpa using Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + ρ) / 2 ≤ 1) he
    refine (RealTransfer.bilinear_probability t hf hg).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left lpNorm_nonneg
      (one_le_mul_of_one_le_of_one_le hM hz)) lpNorm_nonneg
  · have hn : t ≠ 0 := abs_pos.mp (zero_lt_one.trans ht')
    refine (RealTransfer.bilinear_plancherel_normalized hn hE hpos hfin hμ hf hg).trans ?_
    have hz := Real.rpow_le_rpow_of_nonpos hs (by linarith : (1 + ρ) / 2 ≤ |t|) he
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) hz (by positivity) hM'.le) lpNorm_nonneg) lpNorm_nonneg

def tensorMajor (E : Set (Row ℓ)) (D b : ℕ) (z : Spectrum h) :=
  secondBound (rowConstant E * Real.sqrt ((4 * D : ℝ) ^ b))
    ((ℓ : ℝ) / 2) ((b : ℝ) / 2) z

theorem tensorMajor_integrable (hℓ : 2*h < ℓ) (hb : 2*(h+1) < b) :
    Integrable (tensorMajor E D b) (spectral h) := by
  apply secondBound_integrable
  · have ht : 2 * (h : ℝ) < ℓ := by exact_mod_cast hℓ
    linarith
  · have ht : 2 * ((h : ℝ) + 1) < b := by exact_mod_cast hb
    linarith

variable [NeZero q]

/-- The prescribed majorant on the actual spectral space.
No comparison of exponents or loss due to taking a geometric mean is needed. -/
theorem tensor_major (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E)
    (z : Spectrum h) (hq : q = commonDen z.1) {t : ℝ} (ht : ‖z.2‖ ≤ |t|)
    (H : ModSq b q) (hH : IsUnit H)
    (P Q : Middle k b q) (L R : Columns b k q → ModSq k q)
    (u v : Columns b k q → Row ℓ → ℂ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hu' : ∀ i x, ‖u i x‖ ≤ 1) (hv' : ∀ i x, ‖v i x‖ ≤ 1) :
    ‖tensorSum μ (rowWave t)
      (fun i j => arithmeticPhase A z.1 (shifted H P Q L R i j)) u v‖ ≤
      tensorMajor E D b z := by
  have hc := rowConstant_pos E
  have htensor := tensor_bound μ (by positivity :
      0 ≤ rowConstant E * (1 + ‖z.2‖) ^ (-(ℓ : ℝ) / 2))
    (by positivity : 0 ≤ (q : ℝ)^b)
    (fun i j => phase_norm A z.1 (shifted H P Q L R i j))
    (row_bound hE hpos hfin hμ (norm_nonneg _) ht)
    (shifted_operator hp hD z.1 hq H hH P Q L R) (by positivity) u v hu hv hu' hv'
  unfold tensorMajor secondBound
  rw [← hq, Real.rpow_neg (show 0 ≤ (q : ℝ) by positivity), ← neg_div]
  let c := Real.sqrt ((4 * D : ℝ) ^ b)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [show ∀ x y : ℝ, rowConstant E * c * (((q : ℝ) ^ x)⁻¹ * y) =
      (rowConstant E * y * c) / ((q : ℝ) ^ x) by intros; ring]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hq'.le, Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast, mul_comm _ ((q : ℝ) ^ b),
    mul_pow _ c, show c^2 = (4 * D : ℝ)^b from Real.sq_sqrt (by positivity)]
  exact htensor

end Rows

end FiniteBorsuk.MatrixModel.Pivot
