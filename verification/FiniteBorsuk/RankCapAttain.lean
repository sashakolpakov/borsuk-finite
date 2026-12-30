import FiniteBorsuk.RankCapFrame
import LeanShadow.SphericalNullSets

/-!
# Compact superlevels on a projective orbit

The two transforms act contragrediently. If both transformed masses stay
positive, each image contains a direction on which the corresponding
inverse has size comparable to its operator norm. The original points
have pairing bounded away from zero by compactness. Applying the duality
identity to these points bounds the product of the two inverse norms.
-/

noncomputable section
open MeasureTheory Filter Set WithLp Metric ShadowVerification
open scoped Classical Quaternion RealInnerProductSpace Topology

namespace FiniteBorsuk.RankCap


variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n]

local notation "E" => V K n
local notation "S" => U K n
local notation "Op" => (E →L[ℝ] E)
local notation "σ" => angular K n


def Dual (p : Op × Op) : Prop := ∀ x y : E, H (p.1 x) (p.2 y) = H x y

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem Dual.swap {p : Op × Op} (hp : Dual p) : Dual p.swap := by
  intro x y
  rw [← H_star,Prod.fst_swap,Prod.snd_swap,hp,H_star]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [FiniteDimensional ℝ K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem Dual.inner {p : Op × Op} (hp : Dual p) (x y : E) :
    ⟪p.1 x,p.2 y⟫ = ⟪x,y⟫ := by
  rw [← hreal, hp, hreal]

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem Dual.adjoint {p : Op × Op} (hp : Dual p) (x : E) :
    ContinuousLinearMap.adjoint p.2 (p.1 x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,hp.inner]

theorem Dual.bijective {p : Op × Op} (hp : Dual p) : Function.Bijective p.1 := by
  have hi : Function.Injective p.1 := Function.LeftInverse.injective hp.adjoint
  exact ⟨hi,LinearMap.surjective_of_injective (f := p.1.toLinearMap) hi⟩

def asCLE (T : Op) (h : Function.Bijective T) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective T.toLinearMap h).toContinuousLinearEquiv

def cle (p : Op × Op) (hp : Dual p) : E ≃L[ℝ] E := asCLE p.1 hp.bijective

@[simp] theorem cle_apply (p : Op × Op) (hp : Dual p) (x : E) :
    cle p hp x = p.1 x := rfl

def mass (A₀ : Set S) (T : Op) : ℝ :=
  if h : Function.Bijective T then Spherical.transformedArea volume A₀ (asCLE T h) else 0

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [NeZero n] in
theorem mass_eq (A₀ : Set S) (T : Op) (h : Function.Bijective T) :
    mass A₀ T = Spherical.transformedArea volume A₀ (asCLE T h) := dite_eq_left h

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
theorem mass_mem (A₀ : Set S) (T : Op) : mass A₀ T ∈ Icc (0:ℝ) 1 := by
  unfold mass
  split
  · exact ⟨Spherical.area_nonneg volume _, Spherical.area_le_one volume _⟩
  · exact ⟨le_rfl,zero_le_one⟩

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K] [NeZero n] in
theorem isClosed_dual : IsClosed {p : Op × Op | Dual p} := by
  simp only [Dual,Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
  have hx : Continuous (fun p : Op × Op => p.1 x) :=
    continuous_fst.clm_apply continuous_const
  have hy : Continuous (fun p : Op × Op => p.2 y) :=
    continuous_snd.clm_apply continuous_const
  have hcon := (continuous_pair (K:=K) (n:=n)).comp (hx.prodMk hy)
  change Continuous (fun p : Op × Op => H (p.1 x) (p.2 y)) at hcon
  exact hcon

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] in
/-- Any set of prescribed positive area detects a fixed fraction of the
norm of every unit operator. Nullity of each kernel gives the local bound
and compactness of the unit sphere of operators makes it uniform. -/
private theorem detect_unit {δ : ℝ} (hδ : 0 < δ) :
    ∃ d > (0:ℝ), ∀ T ∈ sphere (0:Op) 1, ∀ A : Set S, δ ≤ (σ).real A →
      ∃ x ∈ A, d ≤ ‖T x.val‖ := by
  have : ProperSpace Op := FiniteDimensional.proper ℝ Op
  refine (isCompact_sphere (0:Op) 1).induction_on
    (p := fun W => ∃ d > (0:ℝ), ∀ T ∈ W, ∀ A : Set S, δ ≤ (σ).real A →
      ∃ x ∈ A, d ≤ ‖T x.val‖) ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · rintro U V huv ⟨d,hd,h⟩
    exact ⟨d,hd,fun T ht => h T (huv ht)⟩
  · rintro U V ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    rintro T (h|h) A hA
    · obtain ⟨x,hx,h'⟩ := hu T h A hA
      exact ⟨x,hx,(min_le_left _ _).trans h'⟩
    · obtain ⟨x,hx,h'⟩ := hv T h A hA
      exact ⟨x,hx,(min_le_right _ _).trans h'⟩
  · intro T hT
    have ht : T ≠ 0 := Spherical.unit_ne_zero ⟨T,hT⟩
    have hk : LinearMap.ker T.toLinearMap ≠ ⊤ := by
      intro h
      apply ht
      ext1 x
      exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x
    have hz : σ {x : S | T x.val = 0} = 0 :=
      SphericalNull.subspace_section_null volume _ hk
    obtain ⟨U,hU,ho,hm⟩ := Set.exists_isOpen_lt_of_lt _ (ENNReal.ofReal δ)
      (hz.trans_lt (ENNReal.ofReal_pos.mpr hδ))
    have hc : Continuous (fun x : S => ‖T x.val‖) :=
      (T.continuous.comp continuous_subtype_val).norm
    obtain ⟨a,ha,hmin⟩ := ho.isClosed_compl.isCompact.exists_forall_le' hc.continuousOn
      (fun x hx => norm_pos_iff.mpr (fun h => hx (hU h)))
    refine ⟨ball T (a/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos ha)),
      a/2,half_pos ha,?_⟩
    intro R hR A hA
    have hnot : ¬ A ⊆ U := by
      intro h
      exact (ENNReal.toReal_lt_of_lt_ofReal hm).not_ge (hA.trans (measureReal_mono h))
    obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hnot
    refine ⟨x,hx,?_⟩
    have hb := (T-R).le_opNorm x.val
    rw [sub_apply, mem_sphere_zero_iff_norm.mp x.prop,mul_one] at hb
    have hr := mem_ball.mp hR
    rw [dist_comm,show dist T R = ‖T-R‖ from dist_eq_norm T R] at hr
    linarith [norm_sub_norm_le (T x.val) (R x.val),hmin x hxu]


/-- A lower bound on the area provides a source point at which the action
shrinks by the reciprocal of the norm of the dual operator. -/
private theorem shrink {δ d : ℝ}
    (hd : ∀ T ∈ sphere (0:Op) 1, ∀ A : Set S, δ ≤ (σ).real A →
      ∃ x ∈ A, d ≤ ‖T x.val‖) {A₀ : Set S} {p : Op × Op} (hp : Dual p)
    (h : δ ≤ mass A₀ p.1) :
    ∃ x ∈ A₀, d * ‖p.2‖ * ‖p.1 x.val‖ ≤ 1 := by
  let U := ContinuousLinearMap.adjoint p.2
  have hu : ‖U‖ = ‖p.2‖ := ContinuousLinearMap.adjoint.norm_map _
  have hv : 0 < ‖p.2‖ := by
    suffices he : p.2 ≠ 0 from (norm_pos_iff (a := p.2)).mpr he
    intro he
    obtain ⟨z,hz⟩ := exists_ne (0:E)
    apply hz
    apply hp.swap.bijective.injective
    rw [Prod.fst_swap,he]
    rfl
  have hn : (‖p.2‖⁻¹ • U) ∈ sphere (0:Op) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg hv.le,hu,inv_mul_cancel₀ hv.ne']
  rw [mass_eq A₀ _ hp.bijective] at h
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hd _ hn (Spherical.action (cle p hp) '' A₀) h
  have hx' : 0 < ‖p.1 x.val‖ :=
    norm_pos_iff.mpr (by
      simpa only [map_zero] using hp.bijective.injective.ne (Spherical.unit_ne_zero x))
  refine ⟨x,hx,?_⟩
  have hU : U (p.1 x.val) = x.val := hp.adjoint _
  rw [smul_apply,Spherical.action_coe,cle_apply,map_smul,hU,norm_smul,
    norm_smul,norm_inv,Real.norm_of_nonneg hv.le,norm_inv,norm_norm,mem_sphere_zero_iff_norm.mp x.prop,
    mul_one] at he
  rw [← mul_inv,← one_div,le_div_iff₀ (mul_pos hv hx'),← mul_assoc] at he
  exact he

private theorem bound_norm (A₀ : Set S) (hA₀ : IsCompact A₀)
    (B₀ : Set S) (hB₀ : IsCompact B₀)
    (hi : ∀ x ∈ A₀, ∀ y ∈ B₀, H x.val y.val ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ p : Op × Op, Dual p → ‖p.1‖ = 1 → δ ≤ mass A₀ p.1 →
      δ ≤ mass B₀ p.2 → ‖p.2‖ ≤ D := by
  have hc : Continuous (fun z : S × S => ‖H z.1.val z.2.val‖) := by
    have hf : Continuous (fun z : S × S => z.1.val) := continuous_subtype_val.comp continuous_fst
    have hg : Continuous (fun z : S × S => z.2.val) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_pair (K:=K) (n:=n)).comp (hf.prodMk hg)).norm
  obtain ⟨r,hr,hmin⟩ := (hA₀.prod hB₀).exists_forall_le' hc.continuousOn
    (fun z hz => norm_pos_iff.mpr (hi z.1 hz.1 z.2 hz.2))
  obtain ⟨d,hd,hdet⟩ := detect_unit (K:=K) (n:=n) hδ
  refine ⟨1 / (d*d*r),?_⟩
  intro p hp hn h₁ h₂
  obtain ⟨x,hx,hu⟩ := shrink hdet hp h₁
  obtain ⟨y,hy,hv⟩ := shrink hdet hp.swap h₂
  rw [Prod.fst_swap,Prod.snd_swap,hn,mul_one] at hv
  have hxy : r ≤ ‖p.1 x.val‖ * ‖p.2 y.val‖ := by
    have hg : r ≤ ‖H x.val y.val‖ := hmin (x,y) ⟨hx,hy⟩
    rw [← hp x y] at hg
    exact hg.trans (pairing_le _ _)
  apply (le_div_iff₀ (by positivity : 0 < d*d*r)).mpr
  calc
    ‖p.2‖ * (d*d*r) = (‖p.2‖ * d * d) * r := by ring
    _ ≤ (‖p.2‖ * d * d) * (‖p.1 x.val‖ * ‖p.2 y.val‖) :=
      mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = (d * ‖p.2‖ * ‖p.1 x.val‖) * (d * ‖p.2 y.val‖) := by ring
    _ ≤ 1 := (mul_le_of_le_one_left (by positivity) hu).trans hv

private theorem compact_orbit {W : Type} [NormedAddCommGroup W] [ProperSpace W]
    (d : W × W → Prop) (s : Set W) (A B : W → ℝ)
    (hcl : IsClosed {p | d p}) (hs : ∀ p, d p → p.1 ∈ s ∧ p.2 ∈ s)
    (ha : ContinuousOn A s) (hb : ContinuousOn B s) (ha₀ : ∀ w, A w ∈ Icc 0 1)
    (hb₀ : ∀ w, B w ∈ Icc 0 1)
    (hbound : ∀ δ > 0, ∃ M : ℝ, ∀ p : W × W, d p → ‖p.1‖ = 1 → δ ≤ A p.1 →
      δ ≤ B p.2 → ‖p.2‖ ≤ M)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hf1 : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ 1) (c : ℝ) (hc : 1 < c) :
    IsCompact {p : W × W | d p ∧ ‖p.1‖ = 1 ∧ c ≤ f (A p.1) + B p.2} := by
  let D := {p : W × W | d p ∧ ‖p.1‖ = 1}
  have hD : IsClosed D := hcl.inter (isClosed_eq continuous_fst.norm continuous_const)
  have hm₁ : ContinuousOn (fun p : W × W => A p.1) D :=
    ha.comp continuousOn_fst (fun p h => (hs p h.1).1)
  have hm₂ : ContinuousOn (fun p : W × W => B p.2) D :=
    hb.comp continuousOn_snd (fun p h => (hs p h.1).2)
  have hs := hD.isClosed_le (continuousOn_const (c := c))
    ((hf.comp hm₁ (fun _ _ => ha₀ _)).add hm₂)
  refine (isCompact_iff_isClosed_bounded (α:=W × W)).mpr ⟨?_,?_⟩
  · simpa only [D,mem_ofPred_eq,Pi.add_apply,Function.comp_apply,and_assoc] using hs
  let L := {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ c ≤ f x + 1}
  have hL : IsCompact L :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const (hf.add continuousOn_const)) (fun _ h => h.1)
  have hl : ∀ x ∈ L, 0 < x := by
    rintro x ⟨hx,hy⟩
    refine lt_of_le_of_ne hx.1 ?_
    rintro rfl
    rw [hf0,zero_add] at hy
    exact hc.not_ge hy
  obtain ⟨ε,hε,hmin⟩ := hL.exists_forall_le' continuousOn_id hl
  obtain ⟨M,hB⟩ := hbound _ (lt_min hε (sub_pos.mpr hc))
  refine isBounded_iff_forall_norm_le.mpr ⟨max 1 M,?_⟩
  rintro p ⟨hp,hn,hv⟩
  have hleft : A p.1 ∈ L :=
    ⟨ha₀ _,hv.trans (add_le_add_right (hb₀ _).2 _)⟩
  have hright : c - 1 ≤ B p.2 := by linarith [hf1 _ (ha₀ p.1)]
  rw [Prod.norm_def]
  exact max_le_max hn.le (hB p hp hn ((min_le_left _ _).trans (hmin _ hleft))
    ((min_le_right _ _).trans hright))

set_option maxHeartbeats 1000000 in
/-- The part of the normalized dual orbit where the objective exceeds
the endpoint value by a fixed amount is compact. -/
theorem isCompact_superlevel (A₀ : Set S) (hA₀ : IsCompact A₀)
    (B₀ : Set S) (hB₀ : IsCompact B₀)
    (hi : ∀ x ∈ A₀, ∀ y ∈ B₀, H x.val y.val ≠ 0)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0)
    (hf1 : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ 1) (c : ℝ) (hc : 1 < c)
    (hm' : ContinuousOn (mass B₀) {T | Function.Bijective T})
    (hm : ContinuousOn (mass A₀) {T | Function.Bijective T}) :
    IsCompact {p : Op × Op | Dual p ∧ ‖p.1‖ = 1 ∧ c ≤ f (mass A₀ p.1) + mass B₀ p.2} := by
  have : ProperSpace Op := FiniteDimensional.proper ℝ Op
  exact compact_orbit (W:=Op) (Dual (K:=K) (n:=n)) {T : Op | Function.Bijective T} (mass A₀) (mass B₀)
    (isClosed_dual (K:=K) (n:=n)) (fun _ hp => ⟨hp.bijective,hp.swap.bijective⟩) hm hm'
    (mass_mem A₀) (mass_mem B₀) (fun _ h => bound_norm A₀ hA₀ B₀ hB₀ hi h) f hf hf0 hf1 c hc

end FiniteBorsuk.RankCap
