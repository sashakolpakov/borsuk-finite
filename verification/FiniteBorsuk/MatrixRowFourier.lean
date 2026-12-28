module

public import FiniteBorsuk.MatrixRowRefresh
public import FiniteBorsuk.MatrixRealInversion

/-!
# An integrable bound for real matrix transforms

Freeze the two matrices outside the pivot rows. The linear phases from
the frozen entries can be absorbed into the two marks. Plancherel on
one row gives a majorant independent of the marks. Restriction to the
actual matrix domain costs two powers of its reciprocal cube probability.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

variable {k ℓ h D : ℕ}

local notation "μ₁" => (rowLaw ℓ : Measure (Row ℓ))
local notation "μ₂" => (cubeLaw k ℓ : Measure (Space k ℓ))
local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

private theorem norm_lp_le_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    lpNorm f 2 μ ≤ 1 := by
  refine (lpNorm_mono_real (memLp_const (1 : ℝ)) hf).trans_eq ?_
  simp [lpNorm_const (by norm_num : (2 : ℝ≥0∞) ≠ 0) (NeZero.ne μ)]

/-- Plancherel on the two exposed rows with all other rows fixed. -/
theorem exposed_rows (T : Mat k k) (X Y : Mat k ℓ) (r s : Fin k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ |T r s|)
    (u v : Row ℓ → ℂ) (hu : Measurable u) (hv : Measurable v)
    (nu : ∀ x, ‖u x‖ ≤ 1) (nv : ∀ y, ‖v y‖ ≤ 1) :
    ‖∫ y, ∫ x, wave (slicePair T X Y r s x y) * u x * v y ∂μ₁ ∂μ₁‖ ≤
      rowConstant (rowBox ℓ) * (1 + ρ) ^ (-(ℓ : ℝ) / 2) := by
  let f := slicePair T X Y r s
  let U (x : Row ℓ) := wave (f x 0) * u x
  let V (y : Row ℓ) := wave (f 0 y - f 0 0) * v y
  have hf := continuous_slicePair T X Y r s
  have hU : Measurable U :=
    (continuous_wave.comp (hf.comp (continuous_id.prodMk continuous_const))).measurable.mul hu
  have hV : Measurable V :=
    (continuous_wave.comp ((hf.comp
      (continuous_const.prodMk continuous_id)).sub continuous_const)).measurable.mul hv
  have bU (x : Row ℓ) : ‖U x‖ ≤ 1 := by simpa [U,norm_mul,norm_wave] using nu x
  have bV (y : Row ℓ) : ‖V y‖ ≤ 1 := by simpa [V,norm_mul,norm_wave] using nv y
  have hm := row_bound (rowBox_measurable ℓ) (rowBox_pos ℓ) (rowBox_finite ℓ)
    (rowLaw_eq ℓ) hρ ht U V
    (MemLp.of_bound hU.aestronglyMeasurable 1 (Eventually.of_forall bU))
    (MemLp.of_bound hV.aestronglyMeasurable 1 (Eventually.of_forall bV))
  have hc := rowConstant_pos (rowBox ℓ)
  have he (x y : Row ℓ) : wave (slicePair T X Y r s x y) * u x * v y =
      rowWave (T r s) x y * U x * V y := by
    have hw : wave (T r s * ⟪x,y⟫) = rowWave (T r s) x y := by
      unfold wave rowWave
      push_cast
      congr 1
      ring
    rw [slicePair_split,wave_add,wave_add,hw]
    dsimp [U,V,f]
    ring
  simp_rw [he]
  exact hm.trans ((mul_le_of_le_one_right (mul_nonneg (by positivity) lpNorm_nonneg) (norm_lp_le_one V bV)).trans
    (mul_le_of_le_one_right (by positivity) (norm_lp_le_one U bU)))

private theorem expose (r s : Fin k) :
    MeasurePreserving (fun p : (Space k ℓ × Space k ℓ) × Row ℓ × Row ℓ =>
      (refresh r (p.1.1,p.2.1),refresh s (p.1.2,p.2.2)))
      (((μ₂).prod μ₂).prod ((μ₁).prod μ₁)) ((μ₂).prod μ₂) := by
  have hs : MeasurePreserving Prod.swap ((μ₂).prod μ₁) ((μ₁).prod μ₂) := Measure.measurePreserving_swap
  have hx : MeasurePreserving (fun x : (Space k ℓ × Space k ℓ) × Row ℓ => ((x.1.1,x.2),x.1.2))
      (((μ₂).prod μ₂).prod μ₁) (((μ₂).prod μ₁).prod μ₂) :=
    ((measurePreserving_prodAssoc μ₂ μ₁ μ₂).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ₂).prod hs).comp (measurePreserving_prodAssoc μ₂ μ₂ μ₁))
  exact ((refresh_preserving ℓ r).prod (refresh_preserving ℓ s)).comp
    ((measurePreserving_prodAssoc ((μ₂).prod μ₁) μ₂ μ₁).comp
      ((hx.prod (MeasurePreserving.id μ₁)).comp
        ((measurePreserving_prodAssoc ((μ₂).prod μ₂) μ₁ μ₁).symm MeasurableEquiv.prodAssoc)))

private def integrand (T : Mat k k) (f g : Space k ℓ → ℂ) (p : Space k ℓ × Space k ℓ) :=
  wave (pairing T (Coding.matrix p.1) (Coding.matrix p.2)) * f p.1 * g p.2

private theorem integrand_measurable (T : Mat k k) {f g : Space k ℓ → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (integrand T f g) := by
  refine Measurable.mul (Measurable.mul ?_ (hf.comp measurable_fst)) (hg.comp measurable_snd)
  apply Continuous.measurable
  simp only [pairing_eq,Matrix.mul_apply,Matrix.transpose_apply,Coding.matrix,Matrix.of_apply]
  apply continuous_wave.comp
  fun_prop

theorem cube_transform_bound (T : Mat k k) (r s : Fin k)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ |T r s|) (f g : Space k ℓ → ℂ)
    (hf : Measurable f) (hg : Measurable g) (nf : ∀ x, ‖f x‖ ≤ 1) (ng : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ p, wave (pairing T (Coding.matrix p.1) (Coding.matrix p.2)) * f p.1 * g p.2
      ∂(μ₂).prod μ₂‖ ≤ rowConstant (rowBox ℓ) * (1 + ρ) ^ (-(ℓ : ℝ) / 2) := by
  let W (p : (Space k ℓ × Space k ℓ) × Row ℓ × Row ℓ) :=
    integrand T f g (refresh r (p.1.1,p.2.1),refresh s (p.1.2,p.2.2))
  have h := expose (ℓ := ℓ) r s
  have hw : Measurable W := (integrand_measurable T hf hg).comp h.measurable
  have bw (p) : ‖W p‖ ≤ 1 := by
    simp only [W,integrand,norm_mul,norm_wave,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ng _)).trans (nf _)
  have hi : Integrable W (((μ₂).prod μ₂).prod ((μ₁).prod μ₁)) :=
    Integrable.of_bound hw.aestronglyMeasurable 1 (Eventually.of_forall bw)
  change ‖∫ p, integrand T f g p ∂(μ₂).prod μ₂‖ ≤ _
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (integrand_measurable T hf hg).aestronglyMeasurable]
  change ‖∫ p, W p ∂((μ₂).prod μ₂).prod ((μ₁).prod μ₁)‖ ≤ _
  rw [integral_prod W hi]
  suffices H : ∀ a : Space k ℓ × Space k ℓ, ‖∫ p, W (a,p) ∂(μ₁).prod μ₁‖ ≤
      rowConstant (rowBox ℓ) * (1 + ρ) ^ (-(ℓ : ℝ) / 2) by
    simpa using norm_integral_le_of_norm_le_const (μ := (μ₂).prod μ₂) (Eventually.of_forall H)
  intro a
  have hi' : Integrable (fun p => W (a,p)) ((μ₁).prod μ₁) :=
    Integrable.of_bound (hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (Eventually.of_forall fun p => bw (a,p))
  rw [integral_prod_symm _ hi']
  have hr := rows_ae (rowBox_measurable ℓ) (rowLaw_eq ℓ)
  let u (x : Row ℓ) := f (refresh r (a.1,x))
  let v (y : Row ℓ) := g (refresh s (a.2,y))
  refine le_trans (le_of_eq (congrArg norm ?_))
    (exposed_rows T (clipMatrix a.1) (clipMatrix a.2) r s hρ ht u v
      (hf.comp ((refresh_measurable ℓ r).comp (measurable_const.prodMk measurable_id)))
      (hg.comp ((refresh_measurable ℓ s).comp (measurable_const.prodMk measurable_id)))
      (fun _ => nf _) (fun _ => ng _))
  refine integral_congr_ae (hr.mono fun y hy => integral_congr_ae (hr.mono fun x hx => ?_))
  simp only [W,integrand,refresh_matrix _ _ _ hx,refresh_matrix _ _ _ hy,slicePair,u,v]

theorem Domain.cube_restriction (A : Domain k ℓ) :
    Gauss.uniform A.region = ENNReal.ofReal A.rowCost • (μ₂).restrict A.region := by
  have hsub : A.region ⊆ cubeSet (Axis k ℓ) :=
    fun x hx i _ => abs_le.mp (A.bound x hx i)
  have hp : volume A.region ≠ 0 := fun he => by
    have := A.positive
    rw [measureReal_def, he, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this
  have h₀ : volume (cubeSet (Axis k ℓ)) ≠ 0 := by rw [cubeSet_volume]; positivity
  have ht : volume (cubeSet (Axis k ℓ)) ≠ ⊤ := by rw [cubeSet_volume]; finiteness
  have he : ENNReal.ofReal A.rowCost = (volume A.region)⁻¹ * volume (cubeSet (Axis k ℓ)) :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hp) ht)
  rw [cubeLaw_eq, Gauss.uniform, Gauss.uniform, he, Measure.restrict_smul,
    Measure.restrict_restrict A.measurable, Set.inter_eq_self_of_subset_left hsub,
    smul_smul, mul_assoc, ENNReal.mul_inv_cancel h₀ ht, mul_one]

theorem Domain.region_transform_bound (A : Domain k ℓ)
    (T : Mat k k) (r s : Fin k) {ρ : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ |T r s|)
    (f g : Space k ℓ → ℂ) (hf : Measurable f) (hg : Measurable g)
    (nf : ∀ x, ‖f x‖ ≤ 1) (ng : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ p, wave (pairing T (Coding.matrix p.1) (Coding.matrix p.2)) * f p.1 * g p.2
      ∂(Gauss.uniform A.region).prod (Gauss.uniform A.region)‖ ≤
      A.rowCost * (A.rowCost * (rowConstant (rowBox ℓ) * (1 + ρ) ^ (-(ℓ : ℝ) / 2))) := by
  have hm (u : Space k ℓ → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) (x) :
      ‖A.region.indicator u x‖ ≤ 1 := by
    by_cases hx : x ∈ A.region <;> simp [hx, hu x]
  have he : (A.region ×ˢ A.region).indicator (integrand T f g) =
      integrand T (A.region.indicator f) (A.region.indicator g) := by
    funext p
    by_cases hx : p.1 ∈ A.region <;> by_cases hy : p.2 ∈ A.region <;>
      simp [hx,hy,integrand]
  change ‖∫ p, integrand T f g p
      ∂(Gauss.uniform A.region).prod (Gauss.uniform A.region)‖ ≤ _
  rw [A.cube_restriction, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal A.rowCost_nonneg,
    ← integral_indicator (A.measurable.prod A.measurable), he, norm_smul, norm_smul,
    Real.norm_of_nonneg A.rowCost_nonneg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cube_transform_bound T r s hρ ht _ _ (hf.indicator A.measurable)
      (hg.indicator A.measurable) (hm f nf) (hm g ng)) A.rowCost_nonneg) A.rowCost_nonneg

variable (M : Equations k h) (A : Domain k ℓ) (R : ℝ)

/-- Positive Fourier sign, with the two matrices divided by the grid radius. -/
def boxWave (β : Fin h → ℝ) (p : Space k ℓ × Space k ℓ) : ℂ :=
  wave (pairing (pencil (realFamily M) β) (Coding.matrix (R⁻¹ • p.1))
    (Coding.matrix (R⁻¹ • p.2)))

theorem boxWave_continuous : Continuous (Function.uncurry (boxWave (ℓ := ℓ) M R)) := by
  change Continuous (fun p : (Fin h → ℝ) × Space k ℓ × Space k ℓ => boxWave M R p.1 p.2)
  simp only [boxWave, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply, Coding.matrix,
    Matrix.of_apply, pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply continuous_wave.comp
  fun_prop

def boxTransform (f g : Space k ℓ → ℝ) (β : Fin h → ℝ) : ℂ :=
  ∫ p, ((f p.1 * g p.2 : ℝ) : ℂ) * boxWave M R β p ∂(σ₀).prod σ₀

variable [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]

theorem boxTransform_measurable (f g : Space k ℓ → ℝ) (hf : Measurable f)
    (hg : Measurable g) : Measurable (boxTransform M R f g) := by
  have h : Measurable (fun z : (Fin h → ℝ) × Space k ℓ × Space k ℓ =>
      ((f z.2.1 * g z.2.2 : ℝ) : ℂ) * boxWave M R z.1 z.2) :=
    (Complex.continuous_ofReal.measurable.comp
    ((hf.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd))).mul
      (boxWave_continuous M R).measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem boxTransform_re (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) (β : Fin h → ℝ) :
    (boxTransform M R f g β).re =
      ∫ p, f p.1 * g p.2 * cosine M R β p ∂(σ₀).prod σ₀ := by
  have hi : Integrable (fun p => ((f p.1 * g p.2 : ℝ) : ℂ) * boxWave M R β p)
      ((σ₀).prod σ₀) := by
    have hw : Measurable (boxWave (ℓ := ℓ) M R β) := by
      have hc : Continuous (fun p : Space k ℓ × Space k ℓ => (β,p)) :=
        continuous_const.prodMk continuous_id
      exact ((boxWave_continuous M R).comp hc).measurable
    have hm := (Complex.continuous_ofReal.measurable.comp
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).mul hw
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    rw [norm_mul, boxWave, norm_wave, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (uf _).1 (ug _).1)]
    exact (mul_le_of_le_one_right (uf _).1 (ug _).2).trans (uf _).2
  refine (integral_re hi).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (((f p.1 * g p.2 : ℝ) : ℂ) * boxWave M R β p).re = _
  simp [Complex.mul_re, boxWave, cosine]

variable (hh : 0 < h) (hp : Pivots (realFamily M) D) (hD : 0 < D) (hℓ : 2*h < ℓ)
    (hR : 0 < R) (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)

include hh hp hD hR he in
theorem boxTransform_bound (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) (β : Fin h → ℝ) :
    ‖boxTransform M R f g β‖ ≤
      A.rowCost * (A.rowCost * (rowConstant (rowBox ℓ) * (1 + ‖β‖) ^ (-(ℓ : ℝ) / 2))) := by
  have hpos : 0 < volume (Gauss.realBox k ℓ) := by
    by_contra! hz
    have := measure_univ (μ := Gauss.uniform (Gauss.realBox k ℓ))
    rw [Gauss.uniform, Measure.smul_apply, Measure.restrict_apply_univ,
      nonpos_iff_eq_zero.mp hz, smul_zero] at this
    exact zero_ne_one this
  have hm := Gauss.uniform_scale (Gauss.realBox_compact _ _) hpos hR A.measurable he
  have hm' := hm.prod hm
  let T := pencil (realFamily M) β
  obtain ⟨r,s,ht⟩ := large_entry hh hp hD β
  let pull (u : Space k ℓ → ℝ) (x : Space k ℓ) : ℂ := u (R • x)
  have meas (u : Space k ℓ → ℝ) (hu : Measurable u) : Measurable (pull u) :=
    Complex.continuous_ofReal.measurable.comp (hu.comp (measurable_const_smul R))
  have nb (u : Space k ℓ → ℝ) (hu : ∀ x, u x ∈ Set.Icc 0 1) (x) : ‖pull u x‖ ≤ 1 := by
    change ‖(u (R • x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (hu _).1]
    exact (hu _).2
  refine le_trans (le_of_eq (congrArg norm ?_))
    (A.region_transform_bound T r s (norm_nonneg β) ht _ _ (meas f hf) (meas g hg)
      (nb f uf) (nb g ug))
  change boxTransform M R f g β =
    ∫ p, integrand T (pull f) (pull g) p ∂(Gauss.uniform A.region).prod (Gauss.uniform A.region)
  rw [← hm'.map_eq, integral_map hm'.measurable.aemeasurable
    (integrand_measurable T (meas f hf) (meas g hg)).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  obtain ⟨x,y⟩ := p
  simp only [integrand, pull, Prod.map, smul_inv_smul₀ hR.ne', boxWave, T, Complex.ofReal_mul]
  ring

include hh hp hD hℓ hR he in
theorem boxTransform_majorant :
    ∃ B : (Fin h → ℝ) → ℝ, Integrable B volume ∧
      ∀ f g : Space k ℓ → ℝ, Measurable f → Measurable g →
      (∀ x, f x ∈ Set.Icc 0 1) → (∀ x, g x ∈ Set.Icc 0 1) →
      ∀ β, ‖boxTransform M R f g β‖ ≤ B β := by
  refine ⟨fun β => A.rowCost * (A.rowCost *
    (rowConstant (rowBox ℓ) * (1 + ‖β‖) ^ (-(ℓ : ℝ) / 2))), ?_,
    boxTransform_bound M A R hh hp hD hR he⟩
  have hr : (Module.finrank ℝ (Fin h → ℝ) : ℝ) < (ℓ : ℝ) / 2 := by
    have : 2 * (h : ℝ) < ℓ := by exact_mod_cast hℓ
    simp only [Module.finrank_pi, Fintype.card_fin]
    linarith
  simp only [neg_div]
  exact (((integrable_one_add_norm (μ := volume) hr).const_mul _).const_mul _).const_mul _

include hh hp hD hℓ hR he in
theorem boxTransform_integrable (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) :
    Integrable (boxTransform M R f g) volume := by
  obtain ⟨B,hB,h⟩ := boxTransform_majorant M A R hh hp hD hℓ hR he
  exact hB.mono' (boxTransform_measurable M R f g hf hg).aestronglyMeasurable
    (Eventually.of_forall (h f g hf hg uf ug))

include hh hp hD hℓ hR he in
theorem cosine_integrable (f g : Space k ℓ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (uf : ∀ x, f x ∈ Set.Icc 0 1) (ug : ∀ x, g x ∈ Set.Icc 0 1) :
    Integrable (fun β => ∫ p, f p.1 * g p.2 * cosine M R β p ∂(σ₀).prod σ₀) volume := by
  simp_rw [← boxTransform_re M R f g hf hg uf ug]
  exact (boxTransform_integrable M A R hh hp hD hℓ hR he f g hf hg uf ug).re

end FiniteBorsuk.MatrixModel.Pivot.Mesh
