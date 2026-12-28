module

public import FiniteBorsuk.HurwitzRotation
public import FiniteBorsuk.HurwitzRecovery
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Transitivity of the quaternionic frame action

For two distinct unit vectors x,y, put u = x - y. A rank-one
transformation sends z to z - u ⟨u,x⟩⁻¹ ⟨u,z⟩ with the factors in this
order. It sends x to y, fixes their common orthogonal complement and
preserves the quaternionic form. Applying it twice moves a whole frame.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set WithLp
open scoped Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice.Frame

open Chart Metric

def H (x y : E) : ℍ := form (block x) (block y)

lemma H_self (x : E) : H x x = ↑(‖x‖^2) := by
  rw [H,form_self,← real_inner_self_eq_norm_sq,block_inner]
  simp only [q, Quaternion.inner_self]

lemma H_star (x y : E) : star (H x y) = H y x := form_symm _ _

lemma H_add (x y z : E) : H x (y+z) = H x y + H x z := by
  rw [H,H,H,← form_add_right]
  exact congrArg _ (funext (block_add y z))

lemma H_sub (x y z : E) : H x (y-z) = H x y - H x z := by
  rw [eq_sub_iff_add_eq,← H_add,sub_add_cancel]

lemma sub_H (x y z : E) : H (x-y) z = H x z - H y z := by
  rw [← H_star, H_sub, star_sub, H_star, H_star]

lemma H_turn (q : ℍ) (x y : E) : H x (turn q y) = H x y * q := by
  rw [H, H, ← form_scale_right]
  exact congrArg _ (funext (block_turn q y))

lemma turn_H (q : ℍ) (x y : E) : H (turn q x) y = star q * H x y := by
  rw [← H_star, H_turn, star_mul, H_star]

lemma block_inj : Function.Injective block := by
  intro x y h
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i.2)
    (Arc.e.symm.injective (congrFun h i.1))

private def move (u : E) (d : ℍ) : E →ₗ[ℝ] E where
  toFun z := z - turn (d⁻¹ * H u z) u
  map_add' x y := by
    have he : turn (d⁻¹ * H u (x+y)) u =
        turn (d⁻¹ * H u x) u + turn (d⁻¹ * H u y) u := by
      apply block_inj
      funext i
      simp only [block_add, block_turn, H_add, mul_add]
    rw [he]
    abel
  map_smul' c x := by
    have hs : H u (c • x) = c • H u x := by
      rw [H,H,← form_smul_right]
      exact congrArg _ (funext (block_smul c x))
    have he : turn (d⁻¹ * H u (c • x)) u = c • turn (d⁻¹ * H u x) u := by
      apply block_inj
      funext i
      simp only [block_smul, block_turn, hs, mul_smul_comm]
    rw [he, RingHom.id_apply, smul_sub]

private theorem move_form (u : E) (d : ℍ) (hd : d ≠ 0) (h : H u u = d + star d)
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
    have hu : ‖u‖^2 = 0 := Quaternion.coe_injective (h.trans Quaternion.coe_zero.symm)
    exact he (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu)))
  let I : E →ₗᵢ[ℝ] E := ⟨move u d,fun z => by
    have he := move_form u d hd h z z
    rw [H_self,H_self] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Quaternion.coe_injective he)⟩
  refine ⟨LinearIsometryEquiv.ofSurjective I
    (LinearMap.surjective_of_injective (f := move u d) I.injective),move_form u d hd h,?_,?_⟩
  · change x - turn (d⁻¹*d) u = y
    have ht : turn 1 u = u := block_inj (funext fun i => by rw [block_turn,mul_one])
    rw [inv_mul_cancel₀ hd,ht]
    exact sub_sub_cancel _ _
  · intro z hx hy
    change z - turn (d⁻¹ * H (x-y) z) u = z
    have ht : turn 0 u = 0 := block_inj (funext fun i => by
      rw [block_turn,mul_zero]
      simp [block]
      rfl)
    rw [sub_H,hx,hy,sub_zero,mul_zero,ht,sub_zero]

abbrev Orth := unitary (E →L[ℝ] E)

def asIso : Orth ≃* (E ≃ₗᵢ[ℝ] E) := Unitary.linearIsometryEquiv

/-- The compact symplectic group as a subgroup of real isometries. -/
def symplectic : Subgroup Orth where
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

def act (g : symplectic) (x : S) : S :=
  ⟨asIso g.val x, by rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
                     exact mem_sphere_zero_iff_norm.mp x.property⟩

lemma act_one (x : S) : act 1 x = x := rfl
lemma act_mul (g h : symplectic) (x : S) : act (g*h) x = act g (act h x) := rfl
lemma act_H (g : symplectic) (x y : S) :
    H (act g x) (act g y) = H x y := g.property _ _

lemma move_unit (x y : S) :
    ∃ g : symplectic, act g x = y ∧
      ∀ z : S, H x z = 0 → H y z = 0 → act g z = z := by
  have he : ‖x.val‖ = ‖y.val‖ := (mem_sphere_zero_iff_norm.mp x.property).trans
    (mem_sphere_zero_iff_norm.mp y.property).symm
  obtain ⟨T,hT,ht,hz⟩ := exchange _ _ he
  have h : asIso.symm T ∈ symplectic := by
    intro v w
    rw [asIso.apply_symm_apply]
    exact hT v w
  refine ⟨⟨asIso.symm T,h⟩,Subtype.ext ?_,fun z hx hy => Subtype.ext ?_⟩
  · change asIso (asIso.symm T) x = _
    rw [asIso.apply_symm_apply, ht]
  · change asIso (asIso.symm T) z = _
    rw [asIso.apply_symm_apply,hz z hx hy]

/-- Ordered quaternionic orthonormal pairs form a single orbit. -/
theorem transitive (a b : S) (hab : H a b = 0) (x y : S) (hxy : H x y = 0) :
    ∃ g : symplectic, act g a = x ∧ act g b = y := by
  obtain ⟨g,hg,_⟩ := move_unit a x
  obtain ⟨h,hh,hfix⟩ := move_unit (act g b) y
  refine ⟨h*g,?_,hh⟩
  rw [act_mul,hg]
  apply hfix
  · rw [← hg,act_H,← H_star,hab,star_zero]
  · rw [← H_star,hxy,star_zero]

local instance star_cont : ContinuousStar (E →L[ℝ] E) where
  continuous_star := ContinuousLinearMap.adjoint.continuous

local instance compact_orth : CompactSpace Orth := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_iff_isClosed_bounded).mpr
  exact ⟨isClosed_unitary, (isBounded_iff_forall_norm_le).mpr
    ⟨1,fun u hu => (CStarRing.norm_of_mem_unitary hu).le⟩⟩

lemma continuous_act : Continuous (Function.uncurry act) := by
  unfold Function.uncurry act
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

private lemma continuous_block (i : Fin 5) : Continuous (fun x : E => block x i) :=
  Arc.e.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun k => PiLp.continuous_apply 2 _ (i,k)))

instance compact : CompactSpace symplectic := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {g : Orth | ∀ x y, H (asIso g x) (asIso g y) = H x y}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
  have hc (z : E) : Continuous (fun g : Orth => asIso g z) :=
    continuous_subtype_val.clm_apply continuous_const
  unfold H form
  exact continuous_finsetSum _ fun i _ => ((continuous_block i).comp (hc x)).star.mul
    ((continuous_block i).comp (hc y))

instance measurable : MeasurableSpace symplectic := borel _
instance borelSpace : BorelSpace symplectic := ⟨rfl⟩
instance topological : IsTopologicalGroup symplectic := by infer_instance

def law : Measure symplectic :=
  Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure law where
  measure_univ := by unfold law; exact Measure.haarMeasure_self

instance : law.IsHaarMeasure := by unfold law; infer_instance

instance : law.IsMulRightInvariant := by
  constructor
  intro g
  have hm : Measurable (fun h : symplectic => h*g) := (continuous_mul_const g).measurable
  have : IsProbabilityMeasure (law.map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

open scoped Pointwise

private def cone (A : Set S) : Set E := Ioo (0:ℝ) 1 • (Subtype.val '' A)

private theorem cone_preimage (g : symplectic) (A : Set S) :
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

/-- The normalized angular probability is invariant under the action. -/
theorem act_preserving (g : symplectic) : MeasurePreserving (act g) angular angular := by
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

theorem orbit_measurable (x : S) : Measurable (fun g => act g x) :=
  continuous_act.measurable.comp (measurable_id.prodMk measurable_const)

/-- Every unit vector becomes uniformly distributed under Haar rotation. -/
theorem orbit_preserving (a : S) : MeasurePreserving (fun g => act g a) law angular := by
  refine ⟨orbit_measurable a,?_⟩
  ext A hA
  rw [Measure.map_apply (orbit_measurable a) hA]
  let D := Function.uncurry act ⁻¹' A
  have hd : MeasurableSet D := hA.preimage continuous_act.measurable
  have he (x : S) : law ((fun g => (g,x)) ⁻¹' D) = law ((fun g => act g a) ⁻¹' A) := by
    obtain ⟨g,hg,_⟩ := move_unit a x
    have hs : ((fun h => (h,x)) ⁻¹' D) =
        (fun h => h*g) ⁻¹' ((fun h => act h a) ⁻¹' A) := by
      ext h
      change act h x ∈ A ↔ act (h*g) a ∈ A
      rw [act_mul,hg]
    rw [hs]
    exact (measurePreserving_mul_right law g).measure_preimage
      (hA.preimage (orbit_measurable a)).nullMeasurableSet
  have hf (g : symplectic) : angular (Prod.mk g ⁻¹' D) = angular A :=
    (act_preserving g).measure_preimage hA.nullMeasurableSet
  have eq := (Measure.prod_apply_symm (μ := law) (ν := angular) hd).symm.trans
    (Measure.prod_apply hd)
  simpa only [he,hf,lintegral_const,measure_univ,mul_one] using eq

def incidence (a b : S) : Measure (S × S) := law.map (fun g => (act g a,act g b))

instance (a b : S) : IsProbabilityMeasure (incidence a b) := by
  exact (Measure.isProbabilityMeasure_map_iff
    ((orbit_measurable a).prodMk (orbit_measurable b)).aemeasurable).mpr inferInstance

theorem first (a b : S) : MeasurePreserving Prod.fst (incidence a b) angular := by
  refine ⟨measurable_fst,?_⟩
  rw [incidence,Measure.map_map measurable_fst
    ((orbit_measurable a).prodMk (orbit_measurable b))]
  exact (orbit_preserving a).map_eq

theorem second (a b : S) : MeasurePreserving Prod.snd (incidence a b) angular := by
  refine ⟨measurable_snd,?_⟩
  rw [incidence,Measure.map_map measurable_snd
    ((orbit_measurable a).prodMk (orbit_measurable b))]
  exact (orbit_preserving b).map_eq

theorem support (a b : S) (hab : H a b = 0) :
    ∀ᵐ p ∂incidence a b, H p.1 p.2 = 0 := by
  refine ae_map_iff ?_ ?_ |>.mpr ?_
  · exact ((orbit_measurable a).prodMk (orbit_measurable b)).aemeasurable
  · have hc : Continuous (fun p : S × S => H p.1 p.2) := by
      unfold H form
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_block i).comp (continuous_subtype_val.comp continuous_fst)).star.mul
          ((continuous_block i).comp (continuous_subtype_val.comp continuous_snd))
    exact (isClosed_eq hc continuous_const).measurableSet
  · exact Eventually.of_forall fun g => (act_H g a b).trans hab

/-- The incidence law is independent of the choice of initial orthogonal pair. -/
theorem incidence_eq (a b x y : S) (hab : H a b = 0) (hxy : H x y = 0) :
    incidence x y = incidence a b := by
  obtain ⟨g,rfl,rfl⟩ := transitive a b hab x y hxy
  have h := (measurePreserving_mul_right law g).map_eq
  have he := congrArg (Measure.map (fun k => (act k a,act k b))) h
  rw [Measure.map_map ((orbit_measurable a).prodMk (orbit_measurable b))
    (measurePreserving_mul_right law g).measurable] at he
  exact he

def axis (i : Fin 5) : S :=
  ⟨EuclideanSpace.single (i,0) 1,by
    rw [mem_sphere_zero_iff_norm]
    simp [EuclideanSpace.single]⟩

private theorem axis_other {i j : Fin 5} (h : j ≠ i) : block (axis i) j = 0 := by
  unfold block
  refine (map_eq_zero_iff _ Arc.e.symm.injective).mpr ?_
  ext k
  simp only [axis,EuclideanSpace.single,PiLp.single_apply,
    Prod.mk.injEq,h,false_and,ite_false,PiLp.zero_apply]

theorem axis_orthogonal {i j : Fin 5} (h : i ≠ j) : H (axis i) (axis j) = 0 := by
  unfold H form
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · rw [hk,axis_other h,mul_zero]
  · rw [axis_other hk,star_zero,zero_mul]

/-- A fixed probability on ordered quaternionic orthogonal unit pairs. -/
abbrev orthogonalLaw := incidence (axis 0) (axis 1)

theorem orthogonal_support : ∀ᵐ p ∂orthogonalLaw, H p.1 p.2 = 0 :=
  support _ _ (axis_orthogonal (by decide))

/-- For the actual real twenty-dimensional sphere only an ordinary
pointwise cap inequality is needed in the transfer argument. -/
theorem angular_cap {α : ℝ} (a b : S) (hab : H a b = 0)
    (hcap : ∀ F : Set S, MeasurableSet F →
      (∀ x ∈ F, ∀ y ∈ F, H x y ≠ 0) → angular.real F ≤ α) :
    ∀ A : Set S, MeasurableSet A → incidence a b (A ×ˢ A) = 0 →
      angular.real A ≤ α :=
  Recovery.angular_cap angular law act continuous_act act_one act_preserving
    (fun x y => H x y = 0) act_mul a b (transitive a b hab) hcap

theorem orthogonal_cap {α : ℝ}
    (hcap : ∀ F : Set S, MeasurableSet F →
      (∀ x ∈ F, ∀ y ∈ F, H x y ≠ 0) → angular.real F ≤ α) :
    ∀ A : Set S, MeasurableSet A → orthogonalLaw (A ×ˢ A) = 0 →
      angular.real A ≤ α :=
  angular_cap _ _ (axis_orthogonal (by decide)) hcap

/-- The unit scalars acting on the right within each quaternionic line. -/
abbrev Phase := Metric.sphere (0 : ℍ) 1

def twist (x : S) (r : Phase) : S :=
  ⟨turn r.val x.val,by
    rw [mem_sphere_zero_iff_norm,turn_norm r.val (mem_sphere_zero_iff_norm.mp r.property)]
    exact mem_sphere_zero_iff_norm.mp x.property⟩

theorem twist_continuous : Continuous (Function.uncurry twist) := by
  unfold Function.uncurry twist
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).comp (continuous_pi fun i => ?_)
  refine (PiLp.continuous_apply 2 _ i.2).comp (Arc.e.continuous.comp ?_)
  exact ((continuous_block i.1).comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)

private theorem twist_mul (x : S) (r s : Phase) :
    ∃ t : Phase, twist (twist x r) s = twist x t := by
  refine ⟨⟨r.val*s.val,by rw [mem_sphere_zero_iff_norm,norm_mul,
    mem_sphere_zero_iff_norm.mp r.prop,mem_sphere_zero_iff_norm.mp s.prop,mul_one]⟩,?_⟩
  apply Subtype.ext
  apply block_inj
  funext i
  change block (turn s.val (turn r.val x.val)) i = block (turn (r.val*s.val) x.val) i
  rw [block_turn, block_turn, block_turn, mul_assoc]

/-- The cap statement for compact unions of quaternionic lines, expressed
on the unit sphere. -/
def CapBound (α : ℝ) : Prop :=
  ∀ K : Set S, IsCompact K → (∀ x ∈ K, ∀ r : Phase, twist x r ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, H x y ≠ 0) → angular.real K ≤ α

/-- Inner regularity and saturation by unit phases allow the projective
cap theorem to be applied to arbitrary measurable independent sets. -/
theorem measurable_cap {α : ℝ} (hcap : CapBound α) (F : Set S) (hF : MeasurableSet F)
    (hi : ∀ x ∈ F, ∀ y ∈ F, H x y ≠ 0) : angular.real F ≤ α := by
  have hα : 0 ≤ α := by
    simpa using hcap ∅ isCompact_empty (by simp) (by simp)
  by_contra! he
  obtain ⟨K,hK,hc,hm⟩ := hF.exists_lt_isCompact_of_ne_top (measure_ne_top angular F)
    ((ENNReal.ofReal_lt_iff_lt_toReal hα (measure_ne_top angular F)).mpr he)
  let P := Function.uncurry twist '' (K ×ˢ (univ : Set Phase))
  have hp : IsCompact P := (hc.prod isCompact_univ).image twist_continuous
  have hk : K ⊆ P := by
    intro x hx
    let e : Phase := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
    refine ⟨(x,e),⟨hx,mem_univ _⟩,Subtype.ext ?_⟩
    change turn 1 x.val = x.val
    exact block_inj (funext fun i => by rw [block_turn,mul_one])
  have hlt : α < angular.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hα (measure_ne_top angular K)).mp hm
  refine (hlt.trans_le (measureReal_mono hk)).not_ge (hcap P hp ?_ ?_)
  · rintro _ ⟨⟨x,r⟩,⟨hx,_⟩,rfl⟩ s
    obtain ⟨t,ht⟩ := twist_mul x r s
    exact ⟨(x,t),⟨hx,mem_univ _⟩,ht.symm⟩
  · rintro _ ⟨⟨x,r⟩,⟨hx,_⟩,rfl⟩ _ ⟨⟨y,s⟩,⟨hy,_⟩,rfl⟩
    change H (turn r.val x.val) (turn s.val y.val) ≠ 0
    rw [turn_H,H_turn]
    exact mul_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp r.prop).trans_ne one_ne_zero)))
      (mul_ne_zero (hi x (hK hx) y (hK hy))
        (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp s.prop).trans_ne one_ne_zero)))

/-- From the compact projective statement to the angular input of the
order-five transfer, with the incidence measure completely specified. -/
theorem cap_of_projective {α : ℝ} (hcap : CapBound α) :
    ∀ A : Set S, MeasurableSet A → orthogonalLaw (A ×ˢ A) = 0 →
      angular.real A ≤ α :=
  orthogonal_cap (measurable_cap hcap)

/-- The order-five cap inequality used for the numerical Borsuk bound. -/
def ProjectiveCap : Prop := CapBound (5 / 256)

end FiniteBorsuk.Hurwitz.Lattice.Frame
