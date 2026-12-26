module

public import FiniteBorsuk.HurwitzKernel
public import FiniteBorsuk.Plancherel

/-!
# Rotating the real quaternionic phase

The block decomposition into five quaternions identifies the phase
at a nonzero frequency with the ordinary Euclidean Fourier phase
after a single shell-preserving isometry.
-/

@[expose] public noncomputable section
open MeasureTheory Filter WithLp
open FiniteBorsuk.RealTransfer
open scoped Classical Quaternion RealInnerProductSpace ENNReal

namespace FiniteBorsuk.Hurwitz.Lattice

def block (x : E) (i : Fin 5) : ℍ := Arc.e.symm (toLp 2 (fun k => x (i,k)))

lemma block_inner (x y : E) : ⟪x,y⟫ = ∑ i, ⟪block x i,block y i⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [block,LinearIsometryEquiv.inner_map_map,PiLp.inner_apply]

lemma block_add (x y : E) (i) : block (x+y) i = block x i + block y i := by
  rw [block,block,block,← map_add]
  rfl

lemma block_smul (c : ℝ) (x : E) (i) : block (c • x) i = c • block x i := by
  rw [block,block,← map_smul]
  rfl

def turn (u : ℍ) : E →ₗ[ℝ] E where
  toFun x := toLp 2 (fun i : Axis => Arc.e (block x i.1 * u) i.2)
  map_add' x y := by
    ext k
    simp only [block_add, add_mul, map_add, PiLp.add_apply]
  map_smul' c x := by
    ext k
    simp only [block_smul,smul_mul_assoc,map_smul,PiLp.smul_apply,RingHom.id_apply]

lemma block_turn (u : ℍ) (x : E) (i) : block (turn u x) i = block x i * u :=
  by
    unfold block
    refine (congrArg Arc.e.symm ?_).trans (Arc.e.symm_apply_apply _)
    ext k
    rfl

lemma turn_norm (u : ℍ) (hu : ‖u‖ = 1) (x : E) : ‖turn u x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,block_inner,block_inner x]
  simp only [block_turn,real_inner_self_eq_norm_sq,norm_mul,hu,mul_one]

def rotation (u : ℍ) (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℝ] E :=
  let f : E →ₗᵢ[ℝ] E := ⟨turn u,turn_norm u hu⟩
  LinearIsometryEquiv.ofSurjective f
    (LinearMap.surjective_of_injective (f := turn u) f.injective)

lemma inner_turn (u : ℍ) (x y : E) :
    ⟪u, Chart.form (block x) (block y)⟫ = ⟪turn u x,y⟫ := by
  rw [Chart.form,inner_sum,block_inner]
  simp only [Hurwitz.phase,block_turn]

lemma rotate_phase (t : Arch) (ht : 0 < ‖t‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ x y : E,
      phase (Arc.e.symm t) (Chart.form (block x) (block y)) =
        Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ‖t‖ * ⟪R x,y⟫) := by
  let u := ‖t‖⁻¹ • Arc.e.symm t
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl,norm_smul,norm_inv,norm_norm,LinearIsometryEquiv.norm_map,
      inv_mul_cancel₀ ht.ne']
  have he : Arc.e.symm t = ‖t‖ • u := (smul_inv_smul₀ ht.ne' _).symm
  refine ⟨rotation u hu,fun x y => ?_⟩
  rw [phase,he,real_inner_smul_left,inner_turn,Complex.ofReal_mul,← mul_assoc]
  rfl

def annulus : Set E := {x | ‖x‖ ∈ Set.Icc (1/2 : ℝ) 1}

lemma annulus_measurable : MeasurableSet annulus :=
  measurable_norm measurableSet_Icc

lemma annulus_mass : volume annulus = volume shell := by
  rw [← (PiLp.volume_preserving_toLp Axis).measure_preimage annulus_measurable.nullMeasurableSet]
  exact congrArg volume (Set.ext fun x => (shell_iff x).symm)

lemma annulus_pos : volume annulus ≠ 0 := by
  rw [annulus_mass]
  exact (ENNReal.toReal_pos_iff.mp shell_vol).1.ne'

lemma annulus_fin : volume annulus ≠ ⊤ := by
  rw [annulus_mass]
  exact shell_compact.measure_ne_top

def annulusLaw : Measure E := (volume annulus)⁻¹ • volume.restrict annulus

instance : IsProbabilityMeasure annulusLaw := by
  constructor
  rw [annulusLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel annulus_pos annulus_fin]

lemma rotation_preserving (R : E ≃ₗᵢ[ℝ] E) : MeasurePreserving R annulusLaw annulusLaw := by
  have h := R.measurePreserving.restrict_preimage annulus_measurable
  have hp : R ⁻¹' annulus = annulus := Set.ext fun x => by simp only
    [Set.mem_preimage,annulus,Set.mem_ofPred,LinearIsometryEquiv.norm_map]
  rw [hp] at h
  exact h.smul_measure _

private lemma normalize_lp (f : E → ℂ) :
    lpNorm f 2 annulusLaw =
      Real.sqrt (volume.real annulus)⁻¹ * lpNorm f 2 (volume.restrict annulus) := by
  rw [annulusLaw,← toReal_eLpNorm,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr annulus_fin),
    smul_eq_mul,ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_inv,
    Real.sqrt_eq_rpow,toReal_eLpNorm]
  simp [Measure.real]

lemma scaled_plancherel {t : ℝ} (ht : 0 < t) {f g : E → ℂ}
    (hf : MemLp f 2 annulusLaw) (hg : MemLp g 2 annulusLaw) :
    ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x,y⟫) * f x * g y
        ∂annulusLaw ∂annulusLaw‖ ≤
      (volume.real annulus)⁻¹ * (t^10)⁻¹ * lpNorm f 2 annulusLaw * lpNorm g 2 annulusLaw := by
  have hr : volume.restrict annulus ≤ volume annulus • annulusLaw := by
    rw [annulusLaw,smul_smul,ENNReal.mul_inv_cancel annulus_pos annulus_fin,one_smul]
  have h := bilinear_plancherel_set ht.ne' annulus_measurable annulus_fin
    (hf.of_measure_le_smul annulus_fin hr) (hg.of_measure_le_smul annulus_fin hr)
  have he : -(Module.finrank ℝ E : ℝ) / 2 = -(10:ℕ) := by
    norm_num [E,Axis,finrank_euclideanSpace]
  rw [he,abs_of_pos ht,Real.rpow_neg ht.le,Real.rpow_natCast] at h
  rw [normalize_lp,normalize_lp]
  simp only [annulusLaw,integral_smul_measure,integral_smul,norm_smul,ENNReal.toReal_inv,
    Measure.real]
  generalize hd : (volume annulus).toReal⁻¹ = d
  have hd₀ : 0 ≤ d := hd ▸ by positivity
  rw [Real.norm_of_nonneg hd₀]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hd₀) hd₀).trans_eq ?_
  calc
    _ = d * (t ^ 10)⁻¹ * lpNorm f 2 (volume.restrict annulus) *
        lpNorm g 2 (volume.restrict annulus) * d := by ring
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt hd₀]
      ring

def decay (t : Arch) := ((1 + ‖t‖)^10)⁻¹

def realConstant := 2^10 * max 1 (volume.real annulus)⁻¹

lemma realConstant_pos : 0 < realConstant :=
  mul_pos (by norm_num) (lt_max_of_lt_left zero_lt_one)

lemma dot_bound (t : Arch) {f g : E → ℂ}
    (hf : MemLp f 2 annulusLaw) (hg : MemLp g 2 annulusLaw) :
    ‖∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * ‖t‖ * ⟪x,y⟫) * f x * g y
        ∂annulusLaw ∂annulusLaw‖ ≤
      realConstant * decay t * lpNorm f 2 annulusLaw * lpNorm g 2 annulusLaw := by
  rcases le_total ‖t‖ 1 with hs | hl
  · refine (bilinear_probability ‖t‖ hf hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    apply le_mul_of_one_le_left lpNorm_nonneg
    rw [decay,← div_eq_mul_inv,one_le_div (by positivity),realConstant]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖t‖ ≤ 2) _).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
  · have ht : 0 < ‖t‖ := zero_lt_one.trans_le hl
    refine (scaled_plancherel ht hf hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    rw [realConstant,decay,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀
      (by positivity) (by positivity)]
    have hmax := le_max_right (1:ℝ) (volume.real annulus)⁻¹
    have hb := pow_le_pow_left₀ (show 0 ≤ 1 + ‖t‖ by positivity)
      (by linarith : 1 + ‖t‖ ≤ 2 * ‖t‖) 10
    rw [mul_pow] at hb
    apply (mul_le_mul hmax hb (by positivity) (by positivity)).trans_eq
    ring

def realWave (t : Arch) (x y : E) :=
  phase (Arc.e.symm t) (Chart.form (block x) (block y))

theorem real_bound (t : Arch) (f g : E → ℂ)
    (hf : MemLp f 2 annulusLaw) (hg : MemLp g 2 annulusLaw) :
    ‖∫ y, ∫ x, realWave t x y * f x * g y ∂annulusLaw ∂annulusLaw‖ ≤
      realConstant * decay t * lpNorm f 2 annulusLaw * lpNorm g 2 annulusLaw := by
  by_cases ht : t = 0
  · simpa only [ht,realWave,phase,map_zero,inner_zero_left,norm_zero,Complex.ofReal_zero,
      mul_zero,zero_mul] using dot_bound t hf hg
  obtain ⟨R,hR⟩ := rotate_phase t (norm_pos_iff.mpr ht)
  have hi := rotation_preserving R.symm
  have h := dot_bound t (hf.comp_measurePreserving hi) hg
  rw [← toReal_eLpNorm,eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hi,
    toReal_eLpNorm] at h
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)) h
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  conv_rhs =>
    rw [← (rotation_preserving R).integral_comp R.toMeasurableEquiv.measurableEmbedding]
  simp only [realWave,hR,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]

end FiniteBorsuk.Hurwitz.Lattice
