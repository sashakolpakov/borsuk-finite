import FiniteBorsuk.RealSharpCylinderMesh

/-! Joint convergence at each congruence level to the product of
uniform shell and digit laws, with no thinning of the radii. -/

noncomputable section
open MeasureTheory Filter Set Topology ShadowVerification.Spherical
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Cylinder
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas
  integralBorel residueTopology residueDiscrete digitsMetric digitsOpen

theorem card_digits (s : ℕ) : Fintype.card (Digits s) = (modulus s)^d := by
  have h : Fintype.card (Frequency s) = modulus s := by
    unfold Frequency
    rw [Fintype.card_pi]
    simp [ZMod.card,modulus]
  change Fintype.card (Fin d → Frequency s) = _
  rw [Fintype.card_fun,Fintype.card_fin,h]

theorem digits_uniform (s : ℕ) (g : Digits s → ℝ) :
    (∫ u, g (digits s u) ∂uniformIntegral) =
      (∑ v, g v) / (modulus s : ℝ)^d := by
  letI : uniformIntegral.IsAddLeftInvariant := by unfold uniformIntegral; infer_instance
  let f (v : Digits s) (u : IntegralSpace) := g (digits s u + v)
  have hi (v) : Integrable (f v) uniformIntegral :=
    ((continuous_of_discreteTopology (f:=g)).comp ((continuous_digits s).add
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (v) : (∫ u, f v u ∂uniformIntegral) = ∫ u, g (digits s u) ∂uniformIntegral := by
    obtain ⟨b,hb⟩ := record_surjective s v
    let w : IntegralSpace := fun i => (b i : ScalarRing)
    rw [← integral_add_left_eq_self (fun u => g (digits s u)) w]
    apply integral_congr_ae
    filter_upwards with u
    have hh : digits s (w+u) = digits s u + v := by
      rw [add_comm,← hb]
      funext i p
      exact map_add (PadicInt.toZModPow s) (u i p.val) (w i p.val)
    exact congrArg g hh.symm
  have hs (u) : (∑ v, f v u) = ∑ v, g v :=
    Fintype.sum_equiv (Equiv.addLeft (digits s u)) _ _ (fun v => rfl)
  have hp : 0 < (modulus s : ℝ) := by exact_mod_cast modulus_pos s
  rw [eq_div_iff (pow_pos hp d).ne',mul_comm]
  have h := integral_finsetSum (μ:=uniformIntegral) Finset.univ (fun v _ => hi v)
  simp_rw [hs,he] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,integral_const,probReal_univ,one_smul,
    Finset.card_univ,card_digits,Nat.cast_pow] using h.symm

variable {r : ℕ}
def point (x : Box r) : Ambient :=
  (toCube (coord x), fun i => (integer x i : ScalarRing))

/-- The manuscript's point measure, before normalization by cylinder mass. -/
def empirical (s : Finset (Box r)) : FiniteMeasure Ambient :=
  ⟨ENNReal.ofReal (((r+1:ℕ):ℝ)^d * volume.real shell)⁻¹ •
    (Measure.count.restrict (s : Set (Box r))).map point,
    by
      constructor
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem empirical_integral (s : Finset (Box r)) (g : Ambient → ℝ) (hg : Measurable g) :
    (∫ x, g x ∂(empirical s : Measure Ambient)) =
    (((r+1:ℕ):ℝ)^d * volume.real shell)⁻¹ * ∑ x ∈ s, g (point x) := by
  have hp := shell_vol
  change (∫ x, g x ∂(ENNReal.ofReal (((r+1:ℕ):ℝ)^d * volume.real shell)⁻¹ •
    (Measure.count.restrict (s : Set (Box r))).map point)) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
      integral_map (measurable_of_countable point).aemeasurable hg.aestronglyMeasurable,
      setIntegral_finset _ (f:=fun x => g (point x)) Integrable.of_finite]
  simp [measureReal_def]

def μ : Measure Cube :=
  ((probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ)).map
    (fun x : Angle × ℝ => toCube (fun i => x.2 * x.1.val i))

theorem angle_cont :
    Continuous (fun x : Angle × ℝ => toCube (fun i => x.2 * x.1.val i)) :=
  continuous_toCube.comp (continuous_pi fun i => continuous_snd.mul
    ((EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst)))

instance : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
  angle_cont.measurable.aemeasurable).mpr inferInstance

/-- Place the real component first in the ambient Borel presentation. -/
def paste (p : IntegralSpace × Cube) : Ambient := (p.2,p.1)

theorem paste_cont : Continuous paste := continuous_swap

def law : ProbabilityMeasure Ambient :=
  ⟨(uniformIntegral.prod μ).map paste,
    (Measure.isProbabilityMeasure_map_iff paste_cont.measurable.aemeasurable).mpr inferInstance⟩

theorem mesh_limit_digits {s : ℕ} (g : BoundedContinuousFunction (Cube × Digits s) ℝ) :
    Tendsto (fun r => ∫ z, g (observe s z) ∂(empirical (all r) : Measure Ambient))
      atTop (𝓝 (∫ z, g (observe s z) ∂(law : Measure Ambient))) := by
  choose a ha using record_surjective s
  let q := modulus s
  let F (t) := (∫ x in shell, test g t x) / volume.real shell
  have hh : (∫ z, g (observe s z) ∂(law : Measure Ambient)) = (∑ t, F t) / (q:ℝ)^d := by
    have hu : Continuous (fun z : Ambient => g (observe s z)) :=
      g.continuous.comp (continuous_observe s)
    have hi : Integrable (fun z => g (observe s (paste z))) (uniformIntegral.prod μ) :=
      (hu.comp paste_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ z, g (observe s z) ∂(uniformIntegral.prod μ).map paste) = _
    rw [integral_map (f := fun z => g (observe s z)) paste_cont.measurable.aemeasurable
      hu.measurable.aestronglyMeasurable,integral_prod _ hi]
    refine Eq.trans ?_ (digits_uniform s F)
    apply integral_congr_ae
    filter_upwards with u
    change (∫ x, g (x,digits s u) ∂μ) = _
    rw [μ,integral_map (f := fun x => g (x,digits s u)) angle_cont.measurable.aemeasurable
      (g.continuous.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable]
    exact (polar_shell (test g (digits s u)) (continuous_test g _)).symm
  have ht := tendsto_finsetSum Finset.univ fun t _ =>
    (residue q (modulus_pos s) (a t) (test g t) (continuous_test g t)).div_const
      (volume.real shell)
  rw [hh]
  refine (ht.div_const ((q:ℝ)^d)).congr' ?_
  filter_upwards with r
  rw [empirical_integral _ (fun z => g (observe s z)) (g.continuous.comp (continuous_observe s)).measurable]
  let T (x : Box r) := record s (integer x)
  have hs (t) : (∑ x ∈ (all r).filter (fun x => ∀ i, (q:ℤ) ∣ integer x i - a t i),
        test g t (coord x)) =
      ∑ x ∈ (all r).filter (fun x => T x = t), g (observe s (point x)) := by
    refine Finset.sum_congr ?_ ?_
    · ext x
      simp only [Finset.mem_filter,T,q,← record_eq,ha]
    · intro x hx
      rw [← (Finset.mem_filter.mp hx).2]
      rfl
  simp only [hs,← Finset.sum_div,← Finset.mul_sum]
  rw [Finset.sum_fiberwise]
  have hp : 0 < (q:ℝ) := by exact_mod_cast modulus_pos s
  have hv := shell_vol
  rw [div_pow]
  field_simp

end FiniteBorsuk.RealSharp.System.Cylinder
