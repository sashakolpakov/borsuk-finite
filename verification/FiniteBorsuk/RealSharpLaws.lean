import FiniteBorsuk.RealSharpLists
import FiniteBorsuk.RealSharpLevels
import LeanShadow.SphericalProjective
import Mathlib.Analysis.InnerProductSpace.PiL2
import FiniteBorsuk.RealCharacters
import FiniteBorsuk.RealRadial
import FiniteBorsuk.Selection
import FiniteBorsuk.RealRadii

/-!
# Specialization to the real arithmetic chart and real sphere

The outstanding Fourier inversion is an equality of integrals for
each finite congruence cutoff. The hypotheses contain no independence
bound, cap inequality or estimate on the mass of a neighborhood.
-/

noncomputable section
open MeasureTheory Filter ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact boolMetric

abbrev Eucl := EuclideanSpace ℝ (Fin d)
abbrev Angle := Sphere Eucl

variable {A : System d} [MeasurableSpace A.Params] [BorelSpace A.Params]
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def polarLaw (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]
    (ρ : ProbabilityMeasure ℝ) : Measure (A.Params × Angle × ℝ) :=
  A.law.prod ((probability (volume : Measure Eucl)).prod (ρ : Measure ℝ))

def profile (P : ProbabilityMeasure (Y × Bool)) {π : A.Params × Angle × ℝ → Y} (hπ : Measurable π) :
    Mark A (Angle × ℝ) where
  eval x := density P (π x)
  measurable := (density_measurable P).comp hπ
  bounds _ := density_bounds _ _

omit [BorelSpace Y] in
theorem profile_mass (P : ProbabilityMeasure (Y × Bool)) {π : A.Params × Angle × ℝ → Y}
    {ρ : ProbabilityMeasure ℝ}
    (hπ : MeasurePreserving π (A.polarLaw ρ) (P.map Prod.fst : Measure Y)) :
    score (weight Y) P = ∫ u, ((profile P hπ.measurable).fiber (ρ : Measure ℝ)).average
      (probability (volume : Measure Eucl)) u ∂A.law := by
  let F := profile P hπ.measurable
  let μ := probability (volume : Measure Eucl)
  let η := μ.prod (ρ : Measure ℝ)
  have hF : Integrable F.eval (A.law.prod η) := Mark.integrable_bounded F.measurable F.bounds
  rw [pullback_mass P hπ]
  refine (integral_prod _ hF).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun u => integral_prod _ (F.section_int η u)

abbrev Spectrum := GlobalFrequency × ℝ
def spectrumLaw : Measure Spectrum := Measure.count.prod volume

end FiniteBorsuk.RealSharp.System
end

/-!
# The polar chart and its finite-precision lifts

The full law is the pushforward of Haar measure on the parameter
group, angular probability on the sphere and a radial law. For the
level-j law add an independent Haar vector times the modulus. This
allows arbitrary higher digits while preserving all chart congruences
at the specified level.
-/

open MeasureTheory Filter Topology ShadowVerification.Spherical
open scoped Classical
noncomputable section
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact ambientMetric ambientMeas

abbrev IntegralSpace := Fin d → ScalarRing
abbrev integralBorel : MeasurableSpace IntegralSpace := borel _
attribute [local instance] integralBorel
instance : BorelSpace IntegralSpace := ⟨rfl⟩

def uniformIntegral : Measure IntegralSpace :=
  Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure uniformIntegral where
  measure_univ := by unfold uniformIntegral; exact Measure.addHaarMeasure_self

variable (A : System d)

def chartVector (b : A.Params) : IntegralSpace :=
  fun i p => (A p).plane.chart (b p) i

theorem continuous_chartVector : Continuous A.chartVector := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  have hc : Continuous (fun b : A.Params => (b p).val) :=
    continuous_subtype_val.comp (continuous_apply p)
  change Continuous (fun b : A.Params => (A p).plane.chart (b p) i)
  simp only [Plane.chart, Plane.assemble, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hd := hc.dotProduct hc
  have hi := (continuous_apply i).comp hc
  simp only [Function.comp_def] at hi
  exact (continuous_const.add (continuous_const.mul hi)).add
    ((continuous_const.mul hd).mul continuous_const)

abbrev Domain := A.Params × Angle × ℝ

def chartPoint (x : A.Domain) : Ambient :=
  (fun i => Set.projIcc (-1) 1 (by norm_num) (x.2.2 * (x.2.1.val i)), A.chartVector x.1)

theorem continuous_chartPoint : Continuous A.chartPoint := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (A.continuous_chartVector.comp continuous_fst)
  refine continuous_projIcc.comp (Continuous.mul continuous_snd.snd ?_)
  exact (PiLp.continuous_apply 2 _ i).comp
    (continuous_subtype_val.comp continuous_snd.fst)

def liftPoint (j : ℕ) (x : A.Domain × IntegralSpace) : Ambient :=
  ((A.chartPoint x.1).1, (A.chartPoint x.1).2 + (modulus j : IntegralSpace) * x.2)

theorem continuous_liftPoint (j : ℕ) : Continuous (A.liftPoint j) :=
  (A.continuous_chartPoint.comp continuous_fst).fst.prodMk
    ((A.continuous_chartPoint.comp continuous_fst).snd.add (continuous_const.mul continuous_snd))

variable [MeasurableSpace A.Params] [BorelSpace A.Params] (ρ : ProbabilityMeasure ℝ)

instance polar_probability : IsProbabilityMeasure (A.polarLaw ρ) := by
  unfold polarLaw
  infer_instance

def target : ProbabilityMeasure Ambient :=
  ⟨(A.polarLaw ρ).map A.chartPoint, (Measure.isProbabilityMeasure_map_iff
    A.continuous_chartPoint.measurable.aemeasurable).mpr inferInstance⟩

theorem chart_preserving :
    MeasurePreserving A.chartPoint (A.polarLaw ρ) (A.target ρ : Measure Ambient) :=
  ⟨A.continuous_chartPoint.measurable, rfl⟩

def level (j : ℕ) : ProbabilityMeasure Ambient :=
  ⟨((A.polarLaw ρ).prod uniformIntegral).map (A.liftPoint j),
   (Measure.isProbabilityMeasure_map_iff (A.continuous_liftPoint j).measurable.aemeasurable).mpr
     inferInstance⟩



attribute [local instance] residueTopology residueDiscrete digitsMetric

omit [MeasurableSpace A.Params] [BorelSpace A.Params] in
theorem observe_lift (j : ℕ) (x : A.Domain × IntegralSpace) :
    observe j (A.liftPoint j x) = observe j (A.chartPoint x.1) := by
  refine Prod.ext rfl ?_
  funext i p
  have hdiv : p.val.val^j ∣ modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  simp only [observe, liftPoint, digits, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, map_add,
    map_mul, map_natCast, hz, zero_mul, add_zero]

theorem observe_law (j : ℕ) :
    (A.level ρ j).map (observe j) = (A.target ρ).map (observe j) := by
  apply Subtype.ext
  have hm : Measurable (observe (D := Cube) j) := (continuous_observe _).measurable
  change (((A.polarLaw ρ).prod uniformIntegral).map (A.liftPoint j)).map (observe j) =
    ((A.polarLaw ρ).map A.chartPoint).map (observe j)
  rw [Measure.map_map hm (A.continuous_liftPoint j).measurable,
    Measure.map_map hm A.continuous_chartPoint.measurable]
  have he : observe j ∘ A.liftPoint j = (observe j ∘ A.chartPoint) ∘ Prod.fst :=
    funext (A.observe_lift j)
  rw [he, ← Measure.map_map (hm.comp A.continuous_chartPoint.measurable) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem congruence_limit : Tendsto (A.level ρ) atTop (𝓝 (A.target ρ)) :=
  tendsto_of_matching_digits (D := Cube) (Eventually.of_forall (A.observe_law ρ))

end FiniteBorsuk.RealSharp.System
end

/-!
# Polar integration on the arbitrary-dimensional lattice shell

The grid lives in a product of real lines. The map to Euclidean space
preserves product volume and identifies the defining quadratic form
with the square of the Euclidean norm. In polar coordinates, restricting
to the shell restricts the radius alone.
-/

noncomputable section

open MeasureTheory Filter Set WithLp ShadowVerification.Spherical
open scoped Classical

namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

def shell : Set (Fin d → ℝ) :=
  {x | 1 ≤ 4 * ∑ i, (x i)^2 ∧ ∑ i, (x i)^2 ≤ 1}

theorem shell_bound {x : Fin d → ℝ} (hx : x ∈ shell) (i : Fin d) : |x i| ≤ 1 := by
  have h : (x i)^2 ≤ 1 := le_trans
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    hx.2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem shell_iff (x : Fin d → ℝ) :
    x ∈ shell ↔ ‖toLp 2 x‖ ∈ Icc (1 / 2 : ℝ) 1 := by
  have he : ‖toLp 2 x‖ ^ 2 = ∑ i, (x i)^2 := by
    simpa only [ofLp_toLp, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (toLp 2 x)
  have hn := norm_nonneg (toLp 2 x)
  simp only [shell, mem_ofPred_eq, mem_Icc, ← he]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith

private theorem shell_preimage :
    shell = (fun x : Fin d → ℝ => ‖toLp 2 x‖) ⁻¹' Icc (1 / 2 : ℝ) 1 :=
  Set.ext shell_iff

theorem shell_closed : IsClosed shell := by
  rw [shell_preimage]
  exact isClosed_Icc.preimage (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).norm

theorem shell_measurable : MeasurableSet shell := shell_closed.measurableSet

theorem shell_compact : IsCompact shell := by
  refine (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset shell_closed ?_
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => by rw [Real.norm_eq_abs]; exact shell_bound hx i

theorem shell_finite : volume shell ≠ ⊤ := shell_compact.measure_ne_top

theorem shell_null : volume (frontier shell) = 0 := by
  have hn (r : ℝ) : volume {x : Fin d → ℝ | ‖toLp 2 x‖ = r} = 0 := by
    rw [show {x : Fin d → ℝ | ‖toLp 2 x‖ = r} =
      (toLp 2) ⁻¹' Metric.sphere (0 : Eucl) r from
        Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
    rw [(PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (Metric.isClosed_sphere.measurableSet.nullMeasurableSet), Measure.addHaar_sphere]
  rw [shell_preimage]
  apply measure_mono_null
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).norm.frontier_preimage_subset _)
  rw [frontier_Icc (by norm_num)]
  exact measure_union_null (hn _) (hn _)

private abbrev positiveRadii := Ioi (0 : ℝ)
private abbrev band := (Subtype.val : positiveRadii → ℝ) ⁻¹' Icc (1 / 2 : ℝ) 1

/-- Inverse polar coordinates followed by the map to raw real tuples. -/
private def unpack (p : Angle × positiveRadii) : Fin d → ℝ := fun i => p.2.val * p.1.val i

private theorem unpack_eq :
    unpack = (ofLp : Eucl → Fin d → ℝ) ∘ Subtype.val ∘ (homeomorphUnitSphereProd Eucl).symm := by
  funext p
  simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe]
  rfl

private theorem unpack_preserving :
    MeasurePreserving unpack
      ((volume : Measure Eucl).toSphere.prod (Measure.volumeIoiPow (d-1))) volume := by
  have h := MeasurePreserving.symm (homeomorphUnitSphereProd Eucl).toMeasurableEquiv
    (volume : Measure Eucl).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Eucl - 1 = (d-1) by simp [Eucl]] at h
  have hsub := measurePreserving_subtype_coe (μa := (volume : Measure Eucl))
    (measurableSet_singleton (0 : Eucl)).compl
  rw [restrict_compl_singleton] at hsub
  rw [unpack_eq]
  exact (PiLp.volume_preserving_ofLp (Fin d)).comp (hsub.comp h)

private theorem unpack_embedding : MeasurableEmbedding unpack := by
  rw [unpack_eq]
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding.comp
    ((MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Eucl)).compl).comp
      (homeomorphUnitSphereProd Eucl).symm.measurableEmbedding)

private theorem unpack_shell : unpack ⁻¹' shell = univ ×ˢ band := by
  ext p
  have h : ‖toLp 2 (unpack p)‖ = p.2.val := by
    rw [unpack_eq]
    simp only [Function.comp_apply, homeomorphUnitSphereProd_symm_apply_coe, toLp_ofLp]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.prop,
      mem_sphere_zero_iff_norm.mp p.1.prop, mul_one]
  simp only [mem_preimage, shell_iff, h, mem_prod, mem_univ, true_and, band]

private theorem unpack_restricted :
    MeasurePreserving unpack
      ((volume : Measure Eucl).toSphere.prod ((Measure.volumeIoiPow (d-1)).restrict band))
      (volume.restrict shell) := by
  have h := unpack_preserving.restrict_preimage shell_measurable
  rw [unpack_shell, ← Measure.prod_restrict, Measure.restrict_univ] at h
  exact h

private theorem band_integral (f : ℝ → ℝ) :
    (∫ r in band, f r.val ∂Measure.volumeIoiPow (d-1)) =
      radiusMass (d-1) * ∫ r, f r ∂(radii (d-1) : Measure ℝ) := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ positiveRadii :=
    fun _ hr => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  have h := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))).restrict_preimage
      (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1))
  rw [Measure.restrict_restrict_of_subset hsub] at h
  have hb : MeasurableSet band := measurable_subtype_coe measurableSet_Icc
  have hm : Measurable (fun r : positiveRadii => ENNReal.ofReal (r.val ^ (d-1))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [integral_radii, mul_div_cancel₀ _ (radiusMass_pos (d-1)).ne',
    Measure.volumeIoiPow, restrict_withDensity hb,
    integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (h.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
    (fun x => x^(d-1) * f x))
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    simp only [ENNReal.toReal_ofReal (pow_nonneg r.prop.le (d-1)), smul_eq_mul]

private theorem shell_integral (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) = radiusMass (d-1) *
      ∫ u : Angle, ∫ r, g (fun i => r * u.val i) ∂(radii (d-1) : Measure ℝ)
        ∂(volume : Measure Eucl).toSphere := by
  have hi : IntegrableOn g shell := hg.continuousOn.integrableOn_compact shell_compact
  have hc := (unpack_restricted.integrable_comp_emb unpack_embedding).mpr hi
  change Integrable (fun p => g (unpack p)) _ at hc
  rw [← unpack_restricted.integral_comp unpack_embedding g, integral_prod _ hc,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    band_integral (fun r => g (fun i => r * u.val i)))

theorem shell_volume_eq :
    volume.real shell = radiusMass (d-1) * (volume : Measure Eucl).toSphere.real univ := by
  simpa [Measure.real, integral_const] using shell_integral (fun _ => 1) continuous_const

theorem shell_vol : 0 < volume.real shell := by
  rw [shell_volume_eq]
  apply mul_pos (radiusMass_pos (d-1))
  exact ENNReal.toReal_pos
    (fun h => (volume : Measure Eucl).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

private theorem polar_integrable (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
    Integrable (fun y : Angle × ℝ => g (fun i => y.2 * y.1.val i))
      ((probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ)) := by
  have hc : Continuous (fun y : Angle × ℝ => g (fun i => y.2 * y.1.val i)) := by
    refine hg.comp (continuous_pi fun i => continuous_snd.mul ?_)
    exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_fst)
  have hi := hc.continuousOn.integrableOn_compact
    (μ := (probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ))
    ((isCompact_univ (X := Angle)).prod (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)))
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_eq_self_of_ae_mem (radii_ae (d-1))] at hi
  exact hi

/-- Uniform product volume on the shell decomposes into independent angular
probability and the radial density proportional to the eighth power. -/
theorem polar_shell (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in shell, g x) / volume.real shell =
      ∫ y : Angle × ℝ, g (fun i => y.2 * y.1.val i)
        ∂(probability (volume : Measure Eucl)).prod (radii (d-1) : Measure ℝ) := by
  rw [shell_integral g hg, shell_volume_eq, integral_prod _ (polar_integrable g hg),
    probability, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    mul_div_mul_left _ _ (radiusMass_pos (d-1)).ne', div_eq_inv_mul]
  rfl

end FiniteBorsuk.RealSharp.System
end

/-!
# Uniform finite residues of the lifted real chart

A fiber at observation precision s has two factors. The parameter
must give the prescribed chart at precision min(j,s). Given this,
the higher digits are a translate of the zero fiber of the noise.
Equality of reduced chart points is equality of the doubled parameters,
so the first factor is also a translate, including at the prime two.
-/

noncomputable section
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact integralBorel residueTopology residueDiscrete digitsMetric

local instance uniform_invariant : uniformIntegral.IsAddLeftInvariant := by
  unfold uniformIntegral
  infer_instance

/-- Forgetting a multiple of the modulus does not change any digit. -/
theorem digits_add_modulus (j : ℕ) (v u : IntegralSpace) :
    digits j (v + (modulus j : IntegralSpace) * u) = digits j v := by
  funext i p
  have hd : p.val.val^j ∣ modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [digits, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, map_add, map_mul,
    map_natCast, hz, zero_mul, add_zero]

private theorem local_divisible {j : ℕ} {v u : IntegralSpace} (h : digits j v = digits j u)
    (i : Fin d) (p : Nat.Primes) : (modulus j : ℤ_[p.val]) ∣ v i p - u i p := by
  rw [modulus, Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime
  · intro a b hab
    exact (Nat.coprime_pow_primes j j a.val.prop b.val.prop
      (fun he => hab (Subtype.ext (Subtype.ext he)))).cast
  intro a
  rw [Nat.cast_pow]
  by_cases he : p = a.val
  · subst p
    have hz : PadicInt.toZModPow j (v i a.val) = PadicInt.toZModPow j (u i a.val) :=
      congrFun (congrFun h i) a
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at hz
    exact hz
  · have hu : IsUnit (a.val.val : ℤ_[p.val]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes p.prop a.val.prop).mpr fun h => he (Subtype.ext h)))
    exact (hu.pow j).dvd

/-- Equality of reduced vectors characterizes exactly the translates
obtainable with integral noise. -/
theorem digits_eq_iff_add_modulus (j : ℕ) (v u : IntegralSpace) :
    digits j v = digits j u ↔ ∃ w : IntegralSpace, u + (modulus j : IntegralSpace) * w = v := by
  constructor
  · intro h
    choose w hw using local_divisible h
    refine ⟨w, ?_⟩
    funext i p
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [← hw, add_sub_cancel]
  · rintro ⟨w, rfl⟩
    exact digits_add_modulus j u w

private theorem digits_min (j s : ℕ) (v w : IntegralSpace) :
    digits (min j s) (v + (modulus j : IntegralSpace) * w) = digits (min j s) v :=
  digits_nested _ j (min_le_left _ _) _ _ (digits_add_modulus j v w)

private theorem noise_iff (j s : ℕ) (u v : IntegralSpace) :
    (∃ w : IntegralSpace, digits s (u + (modulus j : IntegralSpace) * w) = digits s v) ↔
      digits (min j s) u = digits (min j s) v := by
  constructor
  · rintro ⟨w, hw⟩
    exact (digits_min j s u w).symm.trans (digits_nested _ s (min_le_right _ _) _ _ hw)
  · intro h
    rcases le_total j s with he | he
    · rw [min_eq_left he] at h
      obtain ⟨w, hw⟩ := (digits_eq_iff_add_modulus _ _ _).mp h.symm
      exact ⟨w, congrArg (digits s) hw⟩
    · refine ⟨0, ?_⟩
      rw [min_eq_right he] at h
      simpa using h

variable (A : System d)

def liftDigits (j s : ℕ) (x : A.Params × IntegralSpace) : Digits s :=
  digits s (A.chartVector x.1 + (modulus j : IntegralSpace) * x.2)

def allowed (j s : ℕ) : Finset (Digits s) :=
  Finset.univ.filter (fun t => ∃ x, A.liftDigits j s x = t)

theorem mem_allowed (j s : ℕ) (x : A.Params × IntegralSpace) :
    A.liftDigits j s x ∈ A.allowed j s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩

theorem allowed_nonempty (j s : ℕ) : (A.allowed j s).Nonempty :=
  ⟨_, A.mem_allowed j s (0,0)⟩

theorem lift_digits_iff (j s : ℕ) (h : j ≤ s) (u : IntegralSpace) :
    digits s u ∈ A.allowed j s ↔ ∃ b : A.Params, digits j u = digits j (A.chartVector b) := by
  rw [allowed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨⟨b,w⟩, he⟩
    exact ⟨b, (digits_nested j s h _ _ he.symm).trans (digits_add_modulus j _ _)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨w, hw⟩ := (digits_eq_iff_add_modulus _ _ _).mp hb
    exact ⟨(b,w), congrArg (digits s) hw⟩

/-- The original integer-grid predicate can be tested at any finer level. -/
theorem digits_admissible (j s : ℕ) (h : j ≤ s) (x : Fin d → ℤ) :
    digits s (fun i => (x i : ScalarRing)) ∈ A.allowed j s ↔ A.admissible j x := by
  rw [A.lift_digits_iff j s h]
  refine exists_congr fun b => ?_
  constructor
  · intro he p i
    simpa only [digits, Pi.intCast_apply, map_intCast, chartVector] using
      congrFun (congrFun he i) p
  · intro he
    funext i p
    simpa only [digits, Pi.intCast_apply, map_intCast, chartVector] using he p i

/-- The chart is injective in twice the parameter at each finite level. -/
theorem chart_digits_iff (s : ℕ) (b c : A.Params) :
    digits s (A.chartVector b) = digits s (A.chartVector c) ↔
      ∀ p : primesThrough s, (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s b p =
        (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s c p := by
  have h (p : primesThrough s) :
      (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s b p =
        (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s c p ↔
      ∀ i, digits s (A.chartVector b) i p = digits s (A.chartVector c) i p := by
    let f := PadicInt.toZModPow (p := p.val.val) s
    let P := (A p.val).plane
    change (2 : ZMod (p.val.val^s)) • P.mapL f (b p.val) =
      (2 : ZMod (p.val.val^s)) • P.mapL f (c p.val) ↔
        ∀ i, (f ∘ P.chart (b p.val)) i = (f ∘ P.chart (c p.val)) i
    rw [← (P.map f).chart_eq_iff, ← P.map_chart, ← P.map_chart]
    exact funext_iff
  constructor
  · exact fun he p => (h p).mpr fun i => congrFun (congrFun he i) p
  · exact fun he => funext fun i => funext fun p => (h p).mp (he p) i

theorem chart_digits_shift (s : ℕ) (b c : A.Params) :
    digits s (A.chartVector (c + b)) = digits s (A.chartVector c) ↔
    digits s (A.chartVector b) = digits s (A.chartVector 0) := by
  rw [A.chart_digits_iff, A.chart_digits_iff]
  exact forall_congr' fun p => by
    simp only [map_add, Pi.add_apply, smul_add, map_zero, Pi.zero_apply, smul_zero,
      add_eq_left]

theorem continuous_liftDigits (j s : ℕ) : Continuous (A.liftDigits j s) :=
  (continuous_digits s).comp ((A.continuous_chartVector.comp continuous_fst).add
    (continuous_const.mul continuous_snd))

private lemma digits_add (s : ℕ) (v w : IntegralSpace) :
    digits s (v+w) = digits s v + digits s w := by
  funext i p
  exact map_add (PadicInt.toZModPow s) (v i p.val) (w i p.val)

/-- Haar mass of the zero fiber for the noise alone. -/
private def noiseZero (j s : ℕ) : ℝ :=
  ∫ w, if digits s ((modulus j : IntegralSpace) * w) = 0 then (1 : ℝ) else 0 ∂uniformIntegral

private theorem noise_integral (j s : ℕ) (u v : IntegralSpace) :
    (∫ w, if digits s (u + (modulus j : IntegralSpace) * w) = digits s v
      then (1 : ℝ) else 0 ∂uniformIntegral) =
      if digits (min j s) u = digits (min j s) v then noiseZero j s else 0 := by
  by_cases he : digits (min j s) u = digits (min j s) v
  · rw [ite_eq_left he]
    obtain ⟨x,hx⟩ := (noise_iff j s u v).mpr he
    rw [← integral_add_left_eq_self (fun w => if digits s (u + (modulus j : IntegralSpace) * w) =
        digits s v then (1 : ℝ) else 0) x]
    apply integral_congr_ae
    filter_upwards with w
    rw [mul_add, ← add_assoc, digits_add, hx]
    simp only [add_eq_left]
  · rw [ite_eq_right he]
    have hz (w : IntegralSpace) : digits s (u + (modulus j : IntegralSpace) * w) ≠ digits s v :=
      fun hw => he ((noise_iff j s u v).mp ⟨w,hw⟩)
    simp [hz]

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

private theorem fiber_integrable (j s : ℕ) (t : Digits s) :
    Integrable (fun x => if A.liftDigits j s x = t then (1 : ℝ) else 0)
      (A.law.prod uniformIntegral) := by
  have h := (isClosed_eq (A.continuous_liftDigits j s)
    (continuous_const (y := t))).measurableSet
  apply ((integrable_const (μ := A.law.prod uniformIntegral) (1 : ℝ)).indicator h).congr
  filter_upwards with x
  simp [Set.indicator_apply]

private def fiberMass (j s : ℕ) (t : Digits s) : ℝ :=
  ∫ x, if A.liftDigits j s x = t then (1 : ℝ) else 0 ∂A.law.prod uniformIntegral

private theorem fiberMass_lift (j s : ℕ) (c : A.Params) (w : IntegralSpace) :
    A.fiberMass j s (A.liftDigits j s (c,w)) =
      ∫ b, if digits (min j s) (A.chartVector b) = digits (min j s) (A.chartVector 0)
        then noiseZero j s else 0 ∂A.law := by
  unfold fiberMass
  rw [integral_prod _ (A.fiber_integrable _ _ _)]
  let F (b : A.Params) := ∫ u, if A.liftDigits j s (b,u) = A.liftDigits j s (c,w)
    then (1 : ℝ) else 0 ∂uniformIntegral
  rw [← integral_add_left_eq_self F c]
  apply integral_congr_ae
  filter_upwards with b
  refine (noise_integral j s (A.chartVector (c+b))
    (A.chartVector c + (modulus j : IntegralSpace) * w)).trans ?_
  rw [digits_min]
  simp only [A.chart_digits_shift]

private theorem fiberMass_eq (j s : ℕ) (t : Digits s) (ht : t ∈ A.allowed j s) :
    A.fiberMass j s t = A.fiberMass j s (A.liftDigits j s (0,0)) := by
  obtain ⟨⟨c,w⟩,rfl⟩ := (Finset.mem_filter.mp ht).2
  rw [A.fiberMass_lift, A.fiberMass_lift]

private theorem lift_integral (j s : ℕ) (g : Digits s → ℝ) :
    (∫ x, g (A.liftDigits j s x) ∂A.law.prod uniformIntegral) =
      (∑ t ∈ A.allowed j s, g t) * A.fiberMass j s (A.liftDigits j s (0,0)) := by
  let H (t : Digits s) (x : A.Params × IntegralSpace) :=
    g t * (if A.liftDigits j s x = t then (1 : ℝ) else 0)
  have hi (t : Digits s) (_ : t ∈ A.allowed j s) :
      Integrable (H t) (A.law.prod uniformIntegral) :=
    (A.fiber_integrable j s t).const_mul _
  have hg (x : A.Params × IntegralSpace) :
      g (A.liftDigits j s x) = ∑ t ∈ A.allowed j s, H t x := by
    simp [H, A.mem_allowed j s x]
  calc
    _ = ∫ x, ∑ t ∈ A.allowed j s, H t x ∂A.law.prod uniformIntegral :=
      integral_congr_ae (Eventually.of_forall hg)
    _ = _ := by
      rw [integral_finsetSum _ hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      unfold H
      rw [integral_const_mul, ← A.fiberMass_eq j s t ht]
      rfl

/-- The normalized lifted law is exactly uniform over the allowed
residue vectors at every observation level, in either order of j and s. -/
theorem lift_average (j s : ℕ) (g : Digits s → ℝ) :
    (∫ x, g (A.liftDigits j s x) ∂A.law.prod uniformIntegral) =
      (∑ t ∈ A.allowed j s, g t) / (A.allowed j s).card := by
  have hc : (0 : ℝ) < (A.allowed j s).card :=
    Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have hu := A.lift_integral j s (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hu
  rw [A.lift_integral, eq_div_iff hc.ne', mul_assoc, mul_comm _ ((A.allowed j s).card : ℝ),
    ← hu, mul_one]

end FiniteBorsuk.RealSharp.System
end
