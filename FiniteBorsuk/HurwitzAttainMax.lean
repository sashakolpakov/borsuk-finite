import FiniteBorsuk.HurwitzAttain
import LeanShadow.JointAreaRegularity

/-!
# A perturbed maximum on the full dual orbit

The logarithmic perturbation is invariant under reciprocal rescaling.
Taking its coefficient sufficiently small keeps its maximum strictly
inside the chosen superlevel of the original objective. Rescaling then
removes the norm constraint from the local comparison.
-/

noncomputable section
open MeasureTheory Filter Set Metric ShadowVerification
open scoped Classical Topology

namespace FiniteBorsuk.Hurwitz.Lattice.Frame

private theorem perturb {X : Type} [TopologicalSpace X] (D : Set X) (N : X → Prop)
    (F P : X → ℝ) (hF : ContinuousOn F D) (hP : ContinuousOn P D)
    (hn : ∀ x ∈ D, ∃ y ∈ D, N y ∧ F y = F x ∧ P y = P x)
    (x : X) (hx : x ∈ D) (hx' : N x) (c : ℝ) (hc : c < F x)
    (hk : IsCompact {z | z ∈ D ∧ N z ∧ c ≤ F z}) :
    ∃ p ∈ D, c < F p ∧ ∃ ε > (0:ℝ), IsLocalMaxOn (fun z => F z + ε * P z) D p := by
  let C := {z | z ∈ D ∧ N z ∧ c ≤ F z}
  have hxC : x ∈ C := ⟨hx,hx',hc.le⟩
  have hCD : C ⊆ D := fun _ h => h.1
  obtain ⟨q,hq,hq'⟩ := hk.exists_isMaxOn ⟨x,hxC⟩ (hP.mono hCD)
  let r := max (P q - P x) 0 + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  let ε := (F x - c)/r
  have he : 0 < ε := div_pos (sub_pos.mpr hc) hr
  have hgap : c + ε * P q < F x + ε * P x := by
    have hl : P q - P x < r :=
      lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have hlt := mul_lt_mul_of_pos_left hl he
    rw [show ε * r = F x - c from div_mul_cancel₀ _ hr.ne'] at hlt
    linarith
  have hobj : ContinuousOn (fun z => F z + ε * P z) C :=
    (hF.mono hCD).add (continuousOn_const.mul (hP.mono hCD))
  obtain ⟨p,hp,hmax⟩ := hk.exists_isMaxOn ⟨x,hxC⟩ hobj
  have hpc : c < F p := by
    have hl : F x + ε * P x ≤ F p + ε * P p := hmax hxC
    have hh : P p ≤ P q := hq' hp
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  refine ⟨p,hp.1,hpc,ε,he,?_⟩
  have hnear : ∀ᶠ y in 𝓝[D] p, c < F y := (hF p hp.1).eventually (lt_mem_nhds hpc)
  change ∀ᶠ y in 𝓝[D] p, F y + ε * P y ≤ F p + ε * P p
  filter_upwards [hnear,self_mem_nhdsWithin] with y hy hyD
  obtain ⟨z,hz,hN,hFy,hPy⟩ := hn y hyD
  rw [← hFy,← hPy]
  exact hmax (show z ∈ C from ⟨hz,hN,hy.le.trans_eq hFy.symm⟩)

theorem mass_id (K : Set S) : mass K (ContinuousLinearMap.id ℝ E) = angular.real K := by
  let I := ContinuousLinearMap.id ℝ E
  have h : Function.Bijective I := Function.bijective_id
  have he : Spherical.action (asCLE I h) = id := by
    funext x
    apply Subtype.ext
    change NormedSpace.normalize x.val = x.val
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.prop)
  rw [mass_eq K _ h,Spherical.transformedArea,he,Set.image_id]
  rfl

private lemma mass_scale (K : Set S) {T : Op} {a : ℝ} (ha : 0 < a)
    (h : Function.Bijective T) (h' : Function.Bijective (a • T)) :
    mass K (a • T) = mass K T := by
  have he : Spherical.action (asCLE (a • T) h') = Spherical.action (asCLE T h) := by
    funext x
    apply Subtype.ext
    change NormedSpace.normalize (a • T x.val) = NormedSpace.normalize (T x.val)
    exact NormedSpace.normalize_smul_of_pos ha _
  rw [mass_eq _ _ h',mass_eq _ _ h,Spherical.transformedArea,Spherical.transformedArea,he]

private lemma active_norm {p : Op × Op} (hp : Dual p) (u : S) :
    ‖p.1 u.val‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  simpa only [map_zero] using hp.bijective.injective.ne (Spherical.unit_ne_zero u)

/-- Reciprocal scalar factors cancel in the pairing and in the sum of
the two logarithms. -/
private lemma scale_pair (K : Set S) (f : ℝ → ℝ) (u : S) (p : Op × Op) (hp : Dual p) :
    ∃ q : Op × Op, Dual q ∧ ‖q.1‖ = 1 ∧
      f (mass K q.1) + mass K q.2 = f (mass K p.1) + mass K p.2 ∧
      Real.log ‖q.1 u.val‖ + Real.log ‖q.2 u.val‖ =
        Real.log ‖p.1 u.val‖ + Real.log ‖p.2 u.val‖ := by
  let a := ‖p.1‖
  have ha : 0 < a := by
    apply norm_pos_iff.mpr
    intro he
    have ht := active_norm hp u
    rw [he] at ht
    exact ht norm_zero
  let q := (a⁻¹ • p.1,a • p.2)
  have hq : Dual q := by
    intro x y
    have hb (c : ℝ) (v : E) : block (c • v) = c • block v := funext (block_smul c v)
    change H (a⁻¹ • p.1 x) (a • p.2 y) = H x y
    rw [← hp x y,H,H,hb,hb,form_smul_left,form_smul_right,inv_smul_smul₀ ha.ne']
  refine ⟨q,hq,?_,?_,?_⟩
  · change ‖a⁻¹ • p.1‖ = 1
    rw [norm_smul,norm_inv,Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ ha.ne'
  · rw [mass_scale K (inv_pos.mpr ha) hp.bijective hq.bijective,
      mass_scale K (T := p.2) ha hp.swap.bijective hq.swap.bijective]
  · have hv : ‖p.2 u.val‖ ≠ 0 := active_norm hp.swap u
    change Real.log ‖a⁻¹ • p.1 u.val‖ + Real.log ‖a • p.2 u.val‖ = _
    rw [norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg ha.le,
      Real.log_mul (inv_ne_zero ha.ne') (active_norm hp u),Real.log_mul ha.ne' hv,
      Real.log_inv]
    ring


/-- On the invertible locus, image mass is represented by the smooth
ratio of the two projective density integrals. -/
theorem continuous_mass (K : Set S) (hK : IsCompact K) :
    ContinuousOn (mass K) {T | Function.Bijective T} := by
  have hc : ContinuousOn (Regularity.areaExtension volume K) {T | Function.Bijective T} :=
    fun T h => (Regularity.contDiffAt_areaExtension volume K
      (asCLE T h)).continuousAt.continuousWithinAt
  apply hc.congr
  intro T h
  rw [mass_eq K T h]
  exact Regularity.transformedArea_eq_extension volume K hK.measurableSet (asCLE T h)

/-- There are two orthogonal axes, so an independent compact set misses
a point. Its projective image has an open complement of positive area. -/
theorem mass_lt_one (K : Set S) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, H x y ≠ 0) (T : Op) : mass K T < 1 := by
  by_cases ht : Function.Bijective T
  · let A := asCLE T ht
    let U := Spherical.action A '' K
    have hu : IsClosed U := (hK.image (Spherical.action_continuous A)).isClosed
    have hne : Uᶜ.Nonempty := by
      by_contra hn
      have hmem (x : S) : x ∈ K := by
        have hx : Spherical.action A x ∈ U := by
          by_contra hz
          exact hn ⟨_,hz⟩
        obtain ⟨y,hy,he⟩ := hx
        exact (Spherical.actionHomeomorph A).injective he ▸ hy
      exact hi _ (hmem (axis 0)) _ (hmem (axis 1)) (axis_orthogonal (by decide))
    have hp : 0 < angular.real Uᶜ := by
      apply ENNReal.toReal_pos _ (measure_ne_top _ _)
      rw [angular,Measure.smul_apply,smul_eq_mul]
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        (hu.isOpen_compl.measure_pos _ hne).ne'
    rw [probReal_compl_eq_one_sub hu.measurableSet] at hp
    rw [mass_eq K _ ht]
    exact sub_pos.mp hp
  · rw [mass,dite_eq_right ht]
    exact zero_lt_one

/-- A strict violation at the identity yields a strict violation at a
local maximum of the perturbed objective on the entire dual orbit. -/
theorem exists_perturbed_max (K : Set S) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, H x y ≠ 0) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 = 0) (hfm : MapsTo f (Icc 0 1) (Icc 0 1))
    (hviol : 1 < f (angular.real K) + angular.real K)
    (u : S) :
    ∃ p : Op × Op, Dual p ∧ 1 < f (mass K p.1) + mass K p.2 ∧
      ∃ ε : ℝ, 0 < ε ∧ IsLocalMaxOn (fun z : Op × Op =>
        f (mass K z.1) + mass K z.2 +
          ε * (Real.log ‖z.1 u.val‖ + Real.log ‖z.2 u.val‖)) {z | Dual z} p := by
  have hm := continuous_mass K hK
  let D := {z : Op × Op | Dual z}
  let F := fun z : Op × Op => f (mass K z.1) + mass K z.2
  let P := fun z : Op × Op => Real.log ‖z.1 u.val‖ + Real.log ‖z.2 u.val‖
  have hm₁ : ContinuousOn (fun p : Op × Op => mass K p.1) D :=
    hm.comp continuousOn_fst (fun _ h => Dual.bijective h)
  have hm₂ : ContinuousOn (fun p : Op × Op => mass K p.2) D :=
    hm.comp continuousOn_snd (fun _ h => (Dual.swap h).bijective)
  have hF : ContinuousOn F D := (hf.comp_continuousOn hm₁).add hm₂
  have h₁ : Continuous (fun p : Op × Op => ‖p.1 u.val‖) :=
    (continuous_fst.clm_apply continuous_const).norm
  have h₂ : Continuous (fun p : Op × Op => ‖p.2 u.val‖) :=
    (continuous_snd.clm_apply continuous_const).norm
  have hP : ContinuousOn P D := (h₁.continuousOn.log (fun _ h => active_norm h u)).add
    (h₂.continuousOn.log (fun _ h => active_norm (Dual.swap h) u))
  let I := ContinuousLinearMap.id ℝ E
  have hv : 1 < F (I,I) := by
    change 1 < f (mass K I) + mass K I
    rwa [show I = _ from rfl,mass_id]
  obtain ⟨c,hc,hc'⟩ := exists_between hv
  have hs := isCompact_superlevel K hK hi f hf.continuousOn hf0
    (fun _ hx => (hfm hx).2) c hc hm
  obtain ⟨p,hp,hg,he⟩ := perturb D (fun z => ‖z.1‖ = 1) F P hF hP (scale_pair K f u)
    (I,I) (fun _ _ => rfl) ContinuousLinearMap.norm_id c hc' hs
  exact ⟨p,hp,hc.trans hg,he⟩

end FiniteBorsuk.Hurwitz.Lattice.Frame
