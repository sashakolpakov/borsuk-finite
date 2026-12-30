module

public import FiniteBorsuk.RankCapScalars
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The uniform law on orthogonal complex or quaternionic pairs

A right-linear rank-one move takes any unit vector to any other and
fixes the common perpendicular. Two such moves transport a whole
orthonormal pair. We can therefore rotate any fixed initial frame
with Haar probability to define the uniform incidence measure.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set WithLp Metric
open scoped RealInnerProductSpace

namespace FiniteBorsuk.RankCap

variable {K : Type} [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K]
  [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] {n : ℕ}

local notation "E" => V K n
local notation "S" => U K n

private def move (u : E) (d : K) : E →ₗ[ℝ] E where
  toFun z := z - turn (d⁻¹ * H u z) u
  map_add' x y := by
    have he : turn (d⁻¹ * H u (x+y)) u =
        turn (d⁻¹ * H u x) u + turn (d⁻¹ * H u y) u := by
      ext i
      simp only [PiLp.add_apply, turn_apply, H_add, mul_add]
    rw [he]
    abel
  map_smul' c x := by
    have hs : H u (c • x) = c • H u x := hs_right c u x
    have he : turn (d⁻¹ * H u (c • x)) u = c • turn (d⁻¹ * H u x) u := by
      ext i
      simp only [PiLp.smul_apply, turn_apply, hs, mul_smul_comm]
    rw [he, RingHom.id_apply, smul_sub]

omit [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] in
private theorem move_form (u : E) (d : K) (hd : d ≠ 0) (h : H u u = d + star d)
    (x y : E) : H (move u d x) (move u d y) = H x y := by
  have he : star (d⁻¹) * H u u * d⁻¹ = star (d⁻¹) + d⁻¹ := by
    rw [h, mul_add, add_mul, mul_assoc, mul_inv_cancel₀ hd, mul_one, star_inv₀,
      inv_mul_cancel₀ (star_ne_zero.mpr hd), one_mul]
  change H (x - turn _ u) (y - turn _ u) = _
  rw [sub_H, H_sub, H_sub, turn_H, turn_H, H_turn, H_turn, star_mul, H_star]
  have he' := congrArg (fun a => H x u * a * H u y) he
  simp only [mul_assoc] at he' ⊢
  rw [he']
  noncomm_ring

omit [NormedStarGroup K] in
theorem exchange (x y : E) (hn : ‖x‖ = ‖y‖) :
    ∃ T : E ≃ₗᵢ[ℝ] E, (∀ v w, H (T v) (T w) = H v w) ∧ T x = y ∧
      ∀ z, H x z = 0 → H y z = 0 → T z = z := by
  by_cases he : x = y
  · exact ⟨1,fun _ _ => rfl,he,fun _ _ _ => rfl⟩
  let u := x - y
  let d := H u x
  have h : H u u = d + star d := by
    unfold d u
    rw [H_star, H_sub, sub_H, sub_H, H_sub, H_self, H_self, hn]
    abel
  have hd : d ≠ 0 := by
    intro hz
    rw [H_self,hz,star_zero,add_zero] at h
    have hu : ‖u‖^2 = 0 := (smul_eq_zero.mp h).resolve_right one_ne_zero
    exact he (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu)))
  let I : E →ₗᵢ[ℝ] E := ⟨move u d,fun z => by
    have he := move_form u d hd h z z
    rw [H_self,H_self] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (smul_left_injective ℝ (one_ne_zero : (1:K) ≠ 0) he)⟩
  refine ⟨LinearIsometryEquiv.ofSurjective I
    (LinearMap.surjective_of_injective (f := move u d) I.injective),move_form u d hd h,?_,?_⟩
  · change x - turn (d⁻¹*d) u = y
    have ht : turn 1 u = u := by ext i; simp [turn_apply]
    rw [inv_mul_cancel₀ hd,ht]
    exact sub_sub_cancel _ _
  · intro z hx hy
    change z - turn (d⁻¹ * H (x-y) z) u = z
    have ht : turn 0 u = 0 := by ext i; simp [turn_apply]
    rw [sub_H,hx,hy,sub_zero,mul_zero,ht,sub_zero]

local notation "Orth" => unitary (E →L[ℝ] E)

def asIso : Orth ≃* (E ≃ₗᵢ[ℝ] E) := Unitary.linearIsometryEquiv

variable (K n) in
/-- The compact group of scalar-linear isometries. -/
def rotations : Subgroup Orth where
  carrier := {g | ∀ x y, H (asIso g x) (asIso g y) = H x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    rw [map_mul]
    exact (hg (asIso h x) (asIso h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    have he := hg (asIso g⁻¹ x) (asIso g⁻¹ y)
    rw [map_inv] at he ⊢
    simpa using he.symm

local notation "G" => rotations K n

def act (g : G) (x : S) : S :=
  ⟨asIso g.val x, by rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
                     exact mem_sphere_zero_iff_norm.mp x.property⟩

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
lemma act_one (x : S) : act 1 x = x := rfl
omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
lemma act_mul (g h : G) (x : S) : act (g*h) x = act g (act h x) := rfl
omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
lemma act_H (g : G) (x y : S) :
    H (act g x).val (act g y).val = H x.val y.val := g.property _ _

omit [NormedStarGroup K] in
lemma move_unit (x y : S) :
    ∃ g : G, act g x = y ∧
      ∀ z : S, H x.val z.val = 0 → H y.val z.val = 0 → act g z = z := by
  have he : ‖x.val‖ = ‖y.val‖ := (mem_sphere_zero_iff_norm.mp x.property).trans
    (mem_sphere_zero_iff_norm.mp y.property).symm
  obtain ⟨T,hT,ht,hz⟩ := exchange _ _ he
  have h : asIso.symm T ∈ G := by
    intro v w
    rw [asIso.apply_symm_apply]
    exact hT v w
  refine ⟨⟨asIso.symm T,h⟩,Subtype.ext ?_,fun z hx hy => Subtype.ext ?_⟩
  · change asIso (asIso.symm T) x = _
    rw [asIso.apply_symm_apply, ht]
  · change asIso (asIso.symm T) z = _
    rw [asIso.apply_symm_apply,hz z hx hy]

omit [NormedStarGroup K] in
/-- Ordered orthonormal pairs form a single orbit. -/
theorem transitive (a b : S) (hab : H a.val b.val = 0) (x y : S) (hxy : H x.val y.val = 0) :
    ∃ g : G, act g a = x ∧ act g b = y := by
  obtain ⟨g,hg,_⟩ := move_unit a x
  obtain ⟨h,hh,hfix⟩ := move_unit (act g b) y
  refine ⟨h*g,?_,hh⟩
  rw [act_mul,hg]
  apply hfix
  · rw [← hg,act_H,← H_star,hab,star_zero]
  · rw [← H_star,hxy,star_zero]

local instance star_cont : ContinuousStar (E →L[ℝ] E) where
  continuous_star := ContinuousLinearMap.adjoint.continuous

variable [NeZero n]

local instance mul_cont : ContinuousMul (E →L[ℝ] E) where
  continuous_mul := continuous_fst.clm_comp continuous_snd

local instance compact_orth : CompactSpace Orth := by
  apply isCompact_iff_compactSpace.mp
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ (E →L[ℝ] E)
  refine (isCompact_iff_isClosed_bounded (α := E →L[ℝ] E) (s := ↑Orth)).mpr ?_
  exact ⟨isClosed_unitary, (isBounded_iff_forall_norm_le).mpr
    ⟨1,fun u hu => (CStarRing.norm_of_mem_unitary hu).le⟩⟩

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [NeZero n] in
lemma continuous_act : Continuous (Function.uncurry (act (K:=K) (n:=n))) := by
  unfold Function.uncurry act
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

instance compact : CompactSpace G := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {g : Orth | ∀ x y, H (asIso g x) (asIso g y) = H x y}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
  have hc (z : E) : Continuous (fun g : Orth => asIso g z) :=
    continuous_subtype_val.clm_apply continuous_const
  exact (continuous_pair (K:=K) (n:=n)).comp ((hc x).prodMk (hc y))

instance measurable : MeasurableSpace G := borel _
instance borelSpace : BorelSpace G := ⟨rfl⟩
set_option synthInstance.maxHeartbeats 100000 in
instance topological : IsTopologicalGroup G := by
  have : IsTopologicalGroup Orth := by infer_instance
  infer_instance

variable (K n) in
def rotationsLaw : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

local notation "haar" => rotationsLaw K n

instance : IsProbabilityMeasure haar where
  measure_univ := by unfold rotationsLaw; exact Measure.haarMeasure_self

instance : (haar).IsHaarMeasure := by unfold rotationsLaw; infer_instance

instance : (haar).IsMulRightInvariant := by
  constructor
  intro g
  have hm : Measurable (fun h : G => h*g) := (continuous_mul_const g).measurable
  have : IsProbabilityMeasure ((haar).map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable [MeasurableSpace K] [BorelSpace K]

variable (K n) in
def angular : Measure S :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

local notation "σ" => angular K n

instance : IsProbabilityMeasure σ := by
  constructor
  rw [angular, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h))
    (measure_ne_top _ _)

open scoped Pointwise

private def cone (A : Set S) : Set E := Ioo (0:ℝ) 1 • (Subtype.val '' A)

omit [NeZero n] [MeasurableSpace K] [BorelSpace K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
private theorem cone_preimage (g : G) (A : Set S) :
    cone (act g ⁻¹' A) = asIso g.val ⁻¹' cone A := by
  ext z
  simp only [cone, mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨act g x,hx,rfl⟩,(map_smul (asIso g.val) r x.val).symm⟩
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,he⟩
    refine ⟨r,hr,_,⟨act g⁻¹ x,?_,rfl⟩,?_⟩
    · rw [mem_preimage,← act_mul,mul_inv_cancel,act_one]
      exact hx
    · apply (asIso g.val).injective
      rw [map_smul]
      change r • (act g (act g⁻¹ x)).val = _
      rw [← act_mul,mul_inv_cancel,act_one,he]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [NeZero n] in
/-- The normalized angular probability is invariant under the action. -/
theorem act_preserving (g : G) : MeasurePreserving (act g) σ σ := by
  have hm : Measurable (act g) :=
    continuous_act.measurable.comp (measurable_const.prodMk measurable_id)
  have hp : MeasurePreserving (act g) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
    refine ⟨hm,?_⟩
    ext A hA
    rw [Measure.map_apply hm hA,Measure.toSphere_apply' _ (hA.preimage hm),
      Measure.toSphere_apply' _ hA]
    congr 1
    change volume (cone (act g ⁻¹' A)) = volume (cone A)
    rw [cone_preimage]
    exact (asIso g.val).measurePreserving.measure_preimage_emb
      (asIso g.val).toHomeomorph.measurableEmbedding _
  exact hp.smul_measure _

omit [NeZero n] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
theorem orbit_measurable (x : S) : Measurable (fun g => act g x) :=
  continuous_act.measurable.comp (measurable_id.prodMk measurable_const)

/-- Every unit vector becomes uniformly distributed under Haar rotation. -/
theorem orbit_preserving (a : S) : MeasurePreserving (fun g => act g a) haar σ := by
  refine ⟨orbit_measurable a,?_⟩
  ext A hA
  rw [Measure.map_apply (orbit_measurable a) hA]
  let D := Function.uncurry act ⁻¹' A
  have hd : MeasurableSet D := hA.preimage continuous_act.measurable
  have he (x : S) : haar ((fun g => (g,x)) ⁻¹' D) = haar ((fun g => act g a) ⁻¹' A) := by
    obtain ⟨g,hg,_⟩ := move_unit a x
    have hs : ((fun h => (h,x)) ⁻¹' D) =
        (fun h => h*g) ⁻¹' ((fun h => act h a) ⁻¹' A) := by
      ext h
      change act h x ∈ A ↔ act (h*g) a ∈ A
      rw [act_mul,hg]
    rw [hs]
    exact (measurePreserving_mul_right haar g).measure_preimage
      (hA.preimage (orbit_measurable a)).nullMeasurableSet
  have hf (g : G) : σ (Prod.mk g ⁻¹' D) = σ A :=
    (act_preserving g).measure_preimage hA.nullMeasurableSet
  have eq := (Measure.prod_apply_symm (μ := haar) (ν := σ) hd).symm.trans
    (Measure.prod_apply hd)
  simpa only [he,hf,lintegral_const,measure_univ,mul_one] using eq

def incidence (a b : S) : Measure (S × S) := (haar).map (fun g => (act g a,act g b))

instance (a b : S) : IsProbabilityMeasure (incidence a b) := by
  exact (Measure.isProbabilityMeasure_map_iff
    ((orbit_measurable a).prodMk (orbit_measurable b)).aemeasurable).mpr inferInstance

theorem first (a b : S) : MeasurePreserving Prod.fst (incidence a b) σ := by
  refine ⟨measurable_fst,?_⟩
  rw [incidence,Measure.map_map measurable_fst
    ((orbit_measurable a).prodMk (orbit_measurable b))]
  exact (orbit_preserving a).map_eq

theorem second (a b : S) : MeasurePreserving Prod.snd (incidence a b) σ := by
  refine ⟨measurable_snd,?_⟩
  rw [incidence,Measure.map_map measurable_snd
    ((orbit_measurable a).prodMk (orbit_measurable b))]
  exact (orbit_preserving b).map_eq

theorem support (a b : S) (hab : H a.val b.val = 0) :
    ∀ᵐ p ∂incidence a b, H p.1.val p.2.val = 0 := by
  refine ae_map_iff ?_ ?_ |>.mpr ?_
  · exact ((orbit_measurable a).prodMk (orbit_measurable b)).aemeasurable
  · have hc : Continuous (fun p : S × S => H p.1.val p.2.val) := by
      exact (continuous_pair (K:=K) (n:=n)).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (isClosed_eq hc continuous_const).measurableSet
  · exact Eventually.of_forall fun g => (act_H g a b).trans hab

/-- The incidence law is independent of the choice of initial orthogonal pair. -/
theorem incidence_eq (a b x y : S) (hab : H a.val b.val = 0) (hxy : H x.val y.val = 0) :
    incidence x y = incidence a b := by
  obtain ⟨g,rfl,rfl⟩ := transitive a b hab x y hxy
  have h := (measurePreserving_mul_right haar g).map_eq
  have he := congrArg (Measure.map (fun k => (act k a,act k b))) h
  rw [Measure.map_map ((orbit_measurable a).prodMk (orbit_measurable b))
    (measurePreserving_mul_right haar g).measurable] at he
  exact he

end FiniteBorsuk.RankCap
