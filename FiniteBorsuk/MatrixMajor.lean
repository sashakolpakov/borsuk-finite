module

public import FiniteBorsuk.MatrixTensor

/-!
# Mixed Fourier estimate on matrix slices

The two active rows are chosen from the real pencil. Freezing the
other rows gives two linear factors and an ordinary Fourier kernel.
The arithmetic variables stay coupled to these rows through the
weights. Their free middle coordinates range over the entire finite
quotient. All constants are independent of the frozen data.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Filter Real
open scoped RealInnerProductSpace ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {ℓ k h b D q : ℕ} {A : Equations k h}

theorem large_entry (hh : 0 < h) (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (β : Fin h → ℝ) : ∃ r s, ‖β‖ ≤ |pencil (realFamily A) β r s| := by
  let : NeZero h := ⟨hh.ne'⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖β i‖) univ_nonempty
  obtain ⟨r, s, he⟩ := hp.entry β i
  refine ⟨r, s, ?_⟩
  have h₁ : ‖β‖ ≤ ‖β i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (mem_univ _)
  have h₂ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₂)

def replaceRow (X : Mat k ℓ) (r : Fin k) (x : Row ℓ) : Mat k ℓ :=
  Matrix.of fun i j => if i = r then x j else X i j

def slicePair (T : Mat k k) (X Y : Mat k ℓ) (r s : Fin k) (x y : Row ℓ) :=
  pairing T (replaceRow X r x) (replaceRow Y s y)

theorem slicePair_split (T : Mat k k) (X Y : Mat k ℓ) (r s : Fin k) (x y : Row ℓ) :
    slicePair T X Y r s x y =
    T r s * ⟪x, y⟫ + slicePair T X Y r s x 0 +
      (slicePair T X Y r s 0 y - slicePair T X Y r s 0 0) := by
  have h : slicePair T X Y r s x y - slicePair T X Y r s x 0 -
      (slicePair T X Y r s 0 y - slicePair T X Y r s 0 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i = r then
        if j = s then T r s * ⟪x, y⟫ else 0 else 0 := by
    simp only [slicePair, pairing_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i = r <;> by_cases hj : j = s <;>
      simp [hi, hj, Matrix.mul_apply, replaceRow, PiLp.inner_apply, mul_comm]
  simp only [sum_ite_irrel, sum_ite_eq', mem_univ, ↓reduceIte, sum_const_zero] at h
  linarith

theorem continuous_slicePair (T : Mat k k) (X Y : Mat k ℓ) (r s : Fin k) :
    Continuous (Function.uncurry (slicePair T X Y r s)) := by
  change Continuous (fun p : Row ℓ × Row ℓ => slicePair T X Y r s p.1 p.2)
  simp only [slicePair, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply,
    replaceRow, Matrix.of_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)
  by_cases hi : i = r <;> by_cases hj : j = s <;> simp only [hi, hj, ↓reduceIte] <;> fun_prop

theorem continuous_wave : Continuous wave := by unfold wave; fun_prop

private theorem wave_inner (t : ℝ) (x y : Row ℓ) :
    wave (t * ⟪x, y⟫) = rowWave t x y := by
  unfold wave rowWave
  push_cast
  congr 1
  ring

variable {E : Set (Row ℓ)} {μ : Measure (Row ℓ)} [IsProbabilityMeasure μ] [NeZero q]

/-- The matrix kernel on two arbitrary slices of a box. -/
theorem slice_major (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E)
    (z : Spectrum h) (hq : q = commonDen z.1) (X Y : Mat k ℓ) (r s : Fin k)
    (ht : ‖z.2‖ ≤ |pencil (realFamily A) z.2 r s|)
    (H : ModSq b q) (hH : IsUnit H)
    (P Q : Middle k b q) (L R : Columns b k q → ModSq k q)
    (u v : Columns b k q → Row ℓ → ℂ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hu' : ∀ i x, ‖u i x‖ ≤ 1) (hv' : ∀ i x, ‖v i x‖ ≤ 1) :
    ‖tensorSum μ (fun x y => wave (slicePair (pencil (realFamily A) z.2) X Y r s x y))
      (fun i j => arithmeticPhase A z.1 (shifted H P Q L R i j)) u v‖ ≤
      tensorMajor E D b z := by
  let T := pencil (realFamily A) z.2
  let f := slicePair T X Y r s
  let U (i : Columns b k q) (x : Row ℓ) := wave (f x 0) * u i x
  let V (j : Columns b k q) (y : Row ℓ) := wave (f 0 y - f 0 0) * v j y
  have hf := continuous_slicePair T X Y r s
  have hU (i) : Measurable (U i) :=
    (continuous_wave.comp (hf.comp (continuous_id.prodMk continuous_const))).measurable.mul (hu i)
  have hV (j) : Measurable (V j) :=
    (continuous_wave.comp ((hf.comp
      (continuous_const.prodMk continuous_id)).sub continuous_const)).measurable.mul (hv j)
  have nu (i) (x) : ‖U i x‖ ≤ 1 := by simpa [U, norm_mul, norm_wave] using hu' i x
  have nv (j) (y) : ‖V j y‖ ≤ 1 := by simpa [V, norm_mul, norm_wave] using hv' j y
  apply le_trans _ (tensor_major hp hD hE hpos hfin hμ z hq ht H hH P Q L R U V hU hV nu nv)
  apply le_of_eq
  apply congrArg norm
  unfold tensorSum
  congr 1
  refine sum_congr rfl fun i _ => integral_congr_ae
    (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun x => ?_))
  dsimp only [U, V, f, T]
  rw [slicePair_split, wave_add, wave_add, wave_inner, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring


section Reorder

variable {S X I : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace I]
    (α : Measure S) (σ : Measure I) (ν : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]

private theorem bounded_int {f : S → ℂ} (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    Integrable f α :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)

private theorem swap_outer (f : S × (I × X) → ℂ) (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    (∫ x, ∫ p, f (x,p) ∂σ.prod ν ∂α) = ∫ i, ∫ x, ∫ y, f (x,i,y) ∂ν ∂α ∂σ := by
  have hi := bounded_int ((α.prod σ).prod ν)
    (f := fun z => f (z.1.1,z.1.2,z.2)) (hf.comp (by fun_prop)) (fun _ => hb _)
  rw [← integral_integral_swap (f := fun x i => ∫ y, f (x,i,y) ∂ν)
    hi.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_prod _ (bounded_int _ (hf.comp (measurable_const.prodMk measurable_id))
      (fun _ => hb _)))

private theorem swap_inner (f : S × (I × X) → ℂ) (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    (∫ x, ∫ p, f (x,p) ∂σ.prod ν ∂α) = ∫ y, ∫ x, ∫ i, f (x,i,y) ∂σ ∂α ∂ν := by
  have hi := bounded_int ((α.prod ν).prod σ)
    (f := fun z => f (z.1.1,z.2,z.1.2)) (hf.comp (by fun_prop)) (fun _ => hb _)
  rw [← integral_integral_swap (f := fun x y => ∫ i, f (x,i,y) ∂σ)
    hi.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_prod_symm _ (bounded_int _ (hf.comp (measurable_const.prodMk measurable_id))
      (fun _ => hb _)))

private theorem reorder (f : (S × I × X) × (S × I × X) → ℂ)
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1) :
    (∫ p, f p ∂(α.prod (σ.prod ν)).prod (α.prod (σ.prod ν))) =
      ∫ a, ∫ c, ∫ i, ∫ y, ∫ x, ∫ j, f ((a,i,x),(c,j,y)) ∂σ ∂ν ∂ν ∂σ ∂α ∂α := by
  have hi := bounded_int ((α.prod (σ.prod ν)).prod (α.prod (σ.prod ν))) hf hb
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  refine (swap_outer (σ.prod ν) α (σ.prod ν) (fun p => f ((a,p.1),p.2))
    (hf.comp (by fun_prop)) (fun _ => hb _)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have hj := bounded_int ((σ.prod ν).prod (σ.prod ν))
    (f := fun p => f ((a,p.1),(c,p.2))) (hf.comp (by fun_prop)) (fun _ => hb _)
  refine (integral_prod _ hj.integral_prod_left).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun i => ?_)
  exact swap_inner ν σ ν (fun p => f ((a,i,p.1),(c,p.2)))
    (hf.comp (by fun_prop)) (fun _ => hb _)

end Reorder

section Uniform

variable (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def uniform : Measure I := ((Fintype.card I : ℝ≥0∞)⁻¹) • Measure.count

instance [Nonempty I] : IsProbabilityMeasure (uniform I) where
  measure_univ := by
    simp only [uniform, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card]
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]

theorem integral_uniform (f : I → ℂ) : (∫ i, f i ∂uniform I) =
    (∑ i, f i) / (Fintype.card I : ℂ) := by
  rw [uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

end Uniform

section Product

variable {S I X : Type*} [MeasurableSpace S] [MeasurableSpace I] [MeasurableSpace X]
    [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    (α : Measure S) [IsProbabilityMeasure α] (ν : Measure X) [IsProbabilityMeasure ν]

def source (I : Type*) [Fintype I] [MeasurableSpace I] :=
  α.prod ((uniform I).prod ν)

theorem integral_source_ae (u v : S → I → X → ℂ) (Φ : S → S → X → X → ℂ)
    (K : S → S → I → I → ℂ) (f : (S × I × X) × (S × I × X) → ℂ)
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1)
    (he : ∀ᵐ y ∂ν, ∀ᵐ x ∂ν, ∀ a c i j, f ((a,i,x),(c,j,y)) =
      Φ a c x y * u a i x * (v c j y * K a c i j)) :
    (∫ p, f p ∂(source α ν I).prod (source α ν I)) =
      ∫ a, ∫ c, tensorSum ν (Φ a c) (K a c) (u a) (v c) ∂α ∂α := by
  rw [source, reorder α (uniform I) ν f hf hb]
  refine integral_congr_ae (Eventually.of_forall fun a => integral_congr_ae
    (Eventually.of_forall fun c => ?_))
  dsimp only
  have hslice (i : I) :
      (∫ y, ∫ x, ∫ j, f ((a,i,x),(c,j,y)) ∂uniform I ∂ν ∂ν) =
      ∫ y, ∫ x, ∫ j, Φ a c x y * u a i x * (v c j y * K a c i j) ∂uniform I ∂ν ∂ν := by
    refine integral_congr_ae (he.mono fun y hy => integral_congr_ae (hy.mono fun x hx => ?_))
    exact integral_congr_ae (Eventually.of_forall fun j => hx a c i j)
  simp_rw [hslice, integral_uniform, ← mul_sum, integral_div, ← sum_div,
    tensorSum]
  ring

theorem integral_source (u v : S → I → X → ℂ) (Φ : S → S → X → X → ℂ)
    (K : S → S → I → I → ℂ) (f : (S × I × X) × (S × I × X) → ℂ)
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1)
    (he : ∀ a c i j x y, f ((a,i,x),(c,j,y)) =
      Φ a c x y * u a i x * (v c j y * K a c i j)) :
    (∫ p, f p ∂(source α ν I).prod (source α ν I)) =
      ∫ a, ∫ c, tensorSum ν (Φ a c) (K a c) (u a) (v c) ∂α ∂α :=
  integral_source_ae α ν u v Φ K f hf hb (Eventually.of_forall fun y =>
    Eventually.of_forall fun x => fun a c i j => he a c i j x y)

end Product

abbrev Input (S : Type*) (k ℓ b q : ℕ) := S × Columns b k q × Row ℓ

instance source_probability {S I X : Type*} [MeasurableSpace S] [MeasurableSpace I]
    [MeasurableSpace X] [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    {α : Measure S} [IsProbabilityMeasure α] {ν : Measure X} [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (source α ν I) := by unfold source; infer_instance

/-- Integrate the active-variable bound against arbitrary probability
laws of the remaining coordinates. The two frozen matrices, two shifts
and both separate terms of the residue pairing may vary with these
coordinates. No smoothness in the frozen coordinates is needed. -/
theorem product_major {S : Type*} [MeasurableSpace S] (α : Measure S)
    [IsProbabilityMeasure α] (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E)
    (z : Spectrum h) (hq : q = commonDen z.1) (X Y : S → Mat k ℓ) (r s : Fin k)
    (ht : ‖z.2‖ ≤ |pencil (realFamily A) z.2 r s|)
    (H : ModSq b q) (hH : IsUnit H)
    (P Q : S → Middle k b q) (L R : S → S → Columns b k q → ModSq k q)
    (u v : S → Columns b k q → Row ℓ → ℂ)
    (hu : ∀ a i, Measurable (u a i)) (hv : ∀ a i, Measurable (v a i))
    (hu' : ∀ a i x, ‖u a i x‖ ≤ 1) (hv' : ∀ a i x, ‖v a i x‖ ≤ 1)
    (f : Input S k ℓ b q × Input S k ℓ b q → ℂ)
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ 1)
    (he : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∀ a c i j, f ((a,i,x),(c,j,y)) =
      wave (slicePair (pencil (realFamily A) z.2) (X a) (Y c) r s x y) * u a i x *
        (v c j y * arithmeticPhase A z.1 (shifted H (P a) (Q c) (L a c) (R a c) i j))) :
    ‖∫ p, f p ∂(source α μ (Columns b k q)).prod (source α μ (Columns b k q))‖ ≤
      tensorMajor E D b z := by
  let Φ (a c : S) (x y : Row ℓ) :=
    wave (slicePair (pencil (realFamily A) z.2) (X a) (Y c) r s x y)
  let K (a c : S) (i j : Columns b k q) :=
    arithmeticPhase A z.1 (shifted H (P a) (Q c) (L a c) (R a c) i j)
  rw [integral_source_ae α μ u v Φ K f hf hb he]
  have norm_avg (g : S → ℂ) (hg : ∀ a, ‖g a‖ ≤ tensorMajor E D b z) :
      ‖∫ a, g a ∂α‖ ≤ tensorMajor E D b z := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const (μ := α)
      (Eventually.of_forall hg)
  exact norm_avg _ fun a => norm_avg _ fun c =>
    slice_major hp hD hE hpos hfin hμ z hq (X a) (Y c) r s ht H hH (P a) (Q c)
      (L a c) (R a c) (u a) (v c) (hu a) (hv c) (hu' a) (hv' c)

end FiniteBorsuk.MatrixModel.Pivot
