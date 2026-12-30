module

public import FiniteBorsuk.HeightArcSpace

/-!
Two-ball estimates with an arbitrary finite arithmetic matrix. The
finite sums here use counting measure. Probability weights can be
included by multiplying f_i and g_j by the square roots of their
masses, and K_ij by both square roots. This leaves exactly the
operator norm on the two corresponding probability spaces.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc.Smooth
open Height

variable {ι κ : Type} {s b : ℝ} {x y : Space}

def combine (T : Finset κ) (K : ι → κ → ℂ) (g : κ → Space → ℂ) (i : ι) :=
  fun z => ∑ j ∈ T, K i j * g j z

def paired (S : Finset ι) (T : Finset κ) (K : ι → κ → ℂ)
    (f : ι → Space → ℂ) (g : κ → Space → ℂ) (t : ℝ) :=
  ∑ i ∈ S, ∑ j ∈ T, K i j * localIntegral (f i) (g j) t

def total (S : Finset ι) (f : ι → Space → ℂ) :=
  Real.sqrt (∑ i ∈ S, lpNorm (f i) 2 volume ^ 2)

theorem combine_supported (T : Finset κ) (K : ι → κ → ℂ) {g : κ → Space → ℂ}
    (hg : ∀ j, BallWeight y s (g j)) (i : ι) :
    BallWeight y s (combine T K g i) := by
  choose M hM using fun j => (hg j).bounded
  constructor
  · exact Finset.measurable_fun_sum T (fun j _ => measurable_const.mul (hg j).measurable)
  · refine ⟨∑ j ∈ T, ‖K i j‖ * M j,fun z => ?_⟩
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM j z) (norm_nonneg _)
  · intro z h
    exact Finset.sum_eq_zero fun j _ => by rw [(hg j).zero z h,mul_zero]

theorem paired_eq (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℂ) {f : ι → Space → ℂ} {g : κ → Space → ℂ}
    (hf : ∀ i, BallWeight x s (f i)) (hg : ∀ j, BallWeight y s (g j)) (t : ℝ) :
    paired S T K f g t = ∑ i ∈ S, localIntegral (f i) (combine T K g i) t := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (j : κ) (_ : j ∈ T) := (amplitude_integrable (hf i) (hg j) t).const_mul (K i j)
  simp only [localIntegral, ← integral_const_mul]
  rw [← integral_finsetSum T hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [combine, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem combine_energy (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℂ) {g : κ → Space → ℂ} (hg : ∀ j, BallWeight y s (g j))
    (hb : 0 ≤ b)
    (hk : ∀ v : κ → ℂ, (∑ i ∈ S, ‖∑ j ∈ T, K i j * v j‖^2) ≤ b^2 * ∑ j ∈ T, ‖v j‖^2) :
    total S (combine T K g) ≤ b * total T g := by
  have hH := combine_supported T K hg
  apply le_of_sq_le_sq _ (mul_nonneg hb (Real.sqrt_nonneg _))
  rw [mul_pow,total,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have eq (i : ι) := norm_sq (μ:=volume) (hH i).measurable.aestronglyMeasurable
  have eq' (j : κ) := norm_sq (μ:=volume) (hg j).measurable.aestronglyMeasurable
  simp_rw [eq,eq']
  rw [← integral_finsetSum _ (fun i _ => (hH i).sq),
    ← integral_finsetSum _ (fun j _ => (hg j).sq),← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun i _ => (hH i).sq))
    ((integrable_finsetSum _ (fun j _ => (hg j).sq)).const_mul _)
    (fun z => hk (fun j => g j z))

theorem paired_weighted (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℂ) {f : ι → Space → ℂ} {g : κ → Space → ℂ}
    (hf : ∀ i, BallWeight x s (f i)) (hg : ∀ j, BallWeight y s (g j))
    (hb : 0 ≤ b)
    (hk : ∀ v : κ → ℂ, (∑ i ∈ S, ‖∑ j ∈ T, K i j * v j‖^2) ≤ b^2 * ∑ j ∈ T, ‖v j‖^2)
    (hs : 0 < s) (hx : 1/3 ≤ ‖x‖ - radius s) (hy : 1/3 ≤ ‖y‖ - radius s)
    (hxy : ⟪x,y⟫ = 0) {w : ℝ → ℝ} {C : ℝ} (hm : Measurable w) (hn : ∀ t, 0 ≤ w t)
    (hp : 0 ≤ C) (hw : Accept (radius s) w C) :
    Integrable (fun t => w t * ‖paired S T K f g t‖) ∧
    (∫ t, w t * ‖paired S T K f g t‖) ≤ 3*C*(2*radius s)*b*total S f*total T g := by
  let H := combine T K g
  let A := 3*C*(2*radius s)
  have hA : 0 ≤ A := by unfold A radius; positivity
  have hH := combine_supported T K hg
  have h (i : ι) := local_weighted (hf i) (hH i) hs hx hy hxy hm hn hp hw
  have hi (i : ι) (_ : i ∈ S) := (h i).1
  have hi' := integrable_finsetSum S hi
  have hu (t : ℝ) : w t * ‖paired S T K f g t‖ ≤
      ∑ i ∈ S, w t * ‖localIntegral (f i) (H i) t‖ := by
    rw [paired_eq S T K hf hg, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hn _)
  have hl (i : ι) : Measurable (localIntegral (f i) (H i)) := by
    let G := fun (t : ℝ) (p : Space × Space) =>
      osc (t*⟪p.1,p.2⟫) * f i p.1 * H i p.2
    have h' : Measurable (Function.uncurry G) := by
      have m := (hf i).measurable
      have n : Measurable (H i) := (hH i).measurable
      unfold Function.uncurry G osc
      fun_prop
    exact (h'.stronglyMeasurable.integral_prod_right (f:=G) (ν:=volume)).measurable
  have m : Measurable (paired S T K f g) := by
    have e : paired S T K f g = fun t => ∑ i ∈ S, localIntegral (f i) (H i) t :=
      funext (paired_eq S T K hf hg)
    rw [e]
    exact Finset.measurable_fun_sum S fun i _ => hl i
  have hI : Integrable (fun t => w t * ‖paired S T K f g t‖) := by
    apply hi'.mono' (hm.mul m.norm).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (hn _) (norm_nonneg _))]
    exact hu t
  refine ⟨hI,(integral_mono hI hi' hu).trans ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans ?_
  have cs : (∑ i ∈ S, lpNorm (f i) 2 volume*lpNorm (H i) 2 volume) ≤
      total S f * total S H := by
    rw [total,total,← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
  have eq (i : ι) : A * lpNorm (f i) 2 volume * lpNorm (H i) 2 volume =
      A * (lpNorm (f i) 2 volume * lpNorm (H i) 2 volume) := mul_assoc _ _ _
  change (∑ i ∈ S, A * lpNorm (f i) 2 volume * lpNorm (H i) 2 volume) ≤ _
  simp_rw [eq]
  rw [← Finset.mul_sum]
  have he := combine_energy S T K hg hb hk
  refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_left he
    (Real.sqrt_nonneg _))) hA).trans ?_
  exact le_of_eq (by unfold A; ring)

end FiniteBorsuk.HeightArc.Smooth
