module

public import FiniteBorsuk.BicliqueCount
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The two perpendicular integral lattices have the same discriminant.
Pairing against a lattice basis identifies the index of their direct
sum in the unimodular ambient grid with either Gram determinant. -/

@[expose] public noncomputable section

open Set Module Submodule MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Biclique

def inc (P : Plane) : lattice P →ₗ[ℤ] grid where
  toFun x := ⟨((x:P):E),x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inc_injective (P : Plane) : Function.Injective (inc P) :=
  fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun u : grid => (u:E)) he))

theorem mem_inc (P : Plane) (x : grid) : x ∈ LinearMap.range (inc P) ↔ (x:E) ∈ P := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (y:P).property
  · exact fun hx => ⟨⟨⟨x,hx⟩,x.property⟩,rfl⟩

/-- The saturated submodule splits over the integers. The quotient
embeds in a real vector space, so is torsion free and free. -/
theorem retraction (P : Plane) :
    ∃ f : grid →ₗ[ℤ] lattice P, ∀ z, f (inc P z) = z := by
  let proj : grid →ₗ[ℤ] (E ⧸ P) := (P.mkQ.restrictScalars ℤ).comp grid.subtype
  let V := LinearMap.range proj
  have hf : Module.Finite ℤ V := Module.Finite.range proj
  have htf : Module.IsTorsionFree ℤ (E ⧸ P) := Module.IsTorsionFree.trans ℝ
  have tf : Module.IsTorsionFree ℤ V :=
    Function.Injective.moduleIsTorsionFree V.subtype V.subtype_injective (fun _ _ => rfl)
  let q : grid →ₗ[ℤ] V := proj.rangeRestrict
  have zero (x : grid) : q x = 0 ↔ (x:E) ∈ P := by
    rw [← Subtype.val_inj]
    change P.mkQ (x:E) = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero _
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective
    proj.range_rangeRestrict
  let g := LinearMap.id (R:=ℤ) (M:=grid) - s.comp q
  have hg (x : grid) : g x ∈ LinearMap.range (inc P) := by
    rw [mem_inc,← zero]
    change q (x - s (q x)) = 0
    have hsq : q (s (q x)) = q x := DFunLike.congr_fun hs (q x)
    rw [map_sub,hsq,sub_self]
  let e := LinearEquiv.ofInjective (inc P) (inc_injective P)
  refine ⟨e.symm.toLinearMap.comp (g.codRestrict _ hg),fun z => ?_⟩
  apply e.injective
  change e (e.symm _) = e z
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change inc P z - s (q (inc P z)) = inc P z
  rw [(zero _).mpr (z:P).property,map_zero,sub_zero]

abbrev gridBasis := axes.restrictScalars ℤ

def pairing (x : grid) : grid →ₗ[ℤ] ℤ :=
  ∑ i, gridBasis.repr x i • gridBasis.coord i

theorem pairing_spec (x y : grid) : (pairing x y : ℝ) = ⟪(x:E),(y:E)⟫ := by
  have rep (v : grid) (i : Fin 9) : (gridBasis.repr v i : ℝ) = (v:E) i :=
    axes.restrictScalars_repr_apply ℤ v i
  rw [pairing,LinearMap.sum_apply,Int.cast_sum]
  rw [← (EuclideanSpace.basisFun (Fin 9) ℝ).sum_inner_mul_inner (x:E) (y:E)]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, Int.cast_mul,rep,rep,
    real_inner_comm (EuclideanSpace.basisFun (Fin 9) ℝ i) (x:E),
    ← OrthonormalBasis.repr_apply_apply,← OrthonormalBasis.repr_apply_apply]
  rfl

theorem perfect (f : grid →ₗ[ℤ] ℤ) : ∃ y : grid, ∀ x, pairing x y = f x := by
  let y := gridBasis.equivFun.symm (fun i => f (gridBasis i))
  have repr (i : Fin 9) : gridBasis.repr y i = f (gridBasis i) :=
    congrFun (gridBasis.equivFun.apply_symm_apply _) i
  refine ⟨y,fun x => ?_⟩
  calc
    pairing x y = f (∑ i, gridBasis.repr x i • gridBasis i) := by
      simp only [pairing,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply,
        repr,map_sum,map_smul]
    _ = f x := by rw [gridBasis.sum_repr]

variable {P : Plane} {ι : Type} [Fintype ι]

def coordinates (b : Basis ι ℤ (lattice P)) : grid →ₗ[ℤ] (ι → ℤ) :=
  LinearMap.pi (fun i => pairing (inc P (b i)))

omit [Fintype ι] in
theorem coord_surjective (b : Basis ι ℤ (lattice P)) : Function.Surjective (coordinates b) := by
  intro v
  obtain ⟨q,hq⟩ := retraction P
  obtain ⟨y,hy⟩ := perfect ((b.constr ℤ v).comp q)
  refine ⟨y,funext fun i => ?_⟩
  change pairing (inc P (b i)) y = v i
  rw [hy,LinearMap.comp_apply,hq,Basis.constr_basis]

theorem coord_ker (hp : Rational P) (b : Basis ι ℤ (lattice P)) :
    LinearMap.ker (coordinates b) = LinearMap.range (inc Pᗮ) := by
  ext x
  rw [LinearMap.mem_ker,mem_inc,P.mem_orthogonal]
  constructor
  · intro hx y hy
    have hi (i : ι) : ⟪((inc P (b i)):E),(x:E)⟫ = 0 := by
      rw [← pairing_spec]
      exact_mod_cast (show pairing (inc P (b i)) x = 0 from congrFun hx i)
    have h : P ≤ (ℝ ∙ (x:E))ᗮ := by
      conv_lhs => rw [← show span ℝ _ = P from hp]
      apply span_le.mpr
      intro z hz
      let u : lattice P := ⟨⟨z,hz.2⟩,hz.1⟩
      change ((inc P u):E) ∈ _
      rw [← b.sum_repr u,map_sum,Submodule.coe_sum]
      exact sum_mem fun i _ => by
        rw [map_smul,Submodule.coe_smul_of_tower]
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (mem_orthogonal_singleton_iff_inner_left.mpr (hi i))
    exact mem_orthogonal_singleton_iff_inner_left.mp (h hy)
  · intro hx
    funext i
    change pairing (inc P (b i)) x = 0
    apply Int.cast_injective (α := ℝ)
    rw [pairing_spec,Int.cast_zero]
    exact hx _ (b i : P).property

def integralBasis (hp : Rational P) : Basis (Fin (finrank ℝ P)) ℤ (lattice P) :=
  let _ := hp.isZLattice
  (Free.chooseBasis ℤ (lattice P)).reindex (Fintype.equivFinOfCardEq (by
    rw [← finrank_eq_card_chooseBasisIndex,ZLattice.rank ℝ]))

theorem Rational.perp (hp : Rational P) : Rational Pᗮ := by
  let b := integralBasis hp
  let f := coordinates b
  have hq := (f.quotKerEquivOfSurjective (coord_surjective b)).finrank_eq
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [hq,finrank_fintype_fun_eq_card,Fintype.card_fin, ZLattice.rank ℝ grid,
    finrank_euclideanSpace_fin, show LinearMap.ker f = _ from coord_ker hp b,
    ← (LinearEquiv.ofInjective (inc Pᗮ) (inc_injective _)).finrank_eq] at h
  have hd := P.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hd
  have he : finrank ℤ (lattice Pᗮ) = finrank ℝ Pᗮ := Nat.add_left_cancel (h.trans hd.symm)
  have hr := Real.finrank_eq_int_finrank_of_discrete (s := (lattice Pᗮ : Set Pᗮ))
    (by rw [Submodule.span_eq]; infer_instance)
  rw [Set.finrank,Set.finrank,Submodule.span_eq,he] at hr
  have ht : span ℝ (lattice Pᗮ : Set Pᗮ) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (hr.trans (finrank_top ℝ (Pᗮ)).symm)
  have hm := congrArg (Submodule.map (Pᗮ).subtype) ht
  rw [Submodule.map_span,Submodule.map_top,(Pᗮ).range_subtype] at hm
  have hset : (Pᗮ).subtype '' (lattice Pᗮ : Set Pᗮ) = {x : E | x ∈ grid ∧ x ∈ Pᗮ} := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu,u.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  rw [hset] at hm
  exact hm

/-- The common discriminant is an integer index in the ambient grid. -/
def discriminant (P : Plane) : ℕ :=
  (LinearMap.range (inc P) ⊔ LinearMap.range (inc Pᗮ)).toAddSubgroup.index

theorem discr_det [DecidableEq ι] (hp : Rational P) (b : Basis ι ℤ (lattice P)) :
    (discriminant P : ℝ) =
    |(Matrix.of (fun i j => ⟪(b i:P),(b j:P)⟫)).det| := by
  let f := coordinates b
  let g := f.comp (inc P)
  have gi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have h : inc P x ∈ LinearMap.ker f := hx
    rw [show LinearMap.ker f = _ from coord_ker hp b,mem_inc] at h
    have he : ((inc P x):E) = 0 :=
      inner_self_eq_zero.mp ((P.mem_orthogonal _).mp h _ (x:P).property)
    exact show x = 0 from Subtype.ext (Subtype.ext he)
  let N := LinearMap.range g
  have ht : Submodule.comap f N = LinearMap.range (inc P) ⊔ LinearMap.range (inc Pᗮ) := by
    rw [show N = _ from LinearMap.range_comp (inc P) f, comap_map_eq]
    exact congrArg (LinearMap.range (inc P) ⊔ ·) (coord_ker hp b)
  have hi : discriminant P = N.toAddSubgroup.index := by
    rw [discriminant,← ht]
    exact AddSubgroup.index_comap_of_surjective N.toAddSubgroup (f:=f.toAddMonoidHom)
      (coord_surjective b)
  let c := b.map (LinearEquiv.ofInjective g gi)
  have id : N.toAddSubgroup.index = ((Pi.basisFun ℤ ι).det ((↑) ∘ c)).natAbs :=
    (Submodule.natAbs_det_basis_change (Pi.basisFun ℤ ι) N c).symm
  rw [hi,id,Nat.cast_natAbs,Int.cast_abs,Basis.det_apply,Int.cast_det]
  apply congrArg abs
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.map_apply,Basis.toMatrix_apply,Pi.basisFun_repr]
  exact pairing_spec (inc P (b i)) (inc P (b j))

theorem Rational.discr (hp : Rational P) : (discriminant P : ℝ) = (D P)^2 := by
  let _ := hp.isZLattice
  let b := integralBasis hp
  let e := stdOrthonormalBasis ℝ P
  let X := e.toBasis.toMatrix (fun i => (b i:P))
  have hm : Matrix.of (fun i j => ⟪(b i:P),(b j:P)⟫) = X.transpose * X := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply,←e.sum_inner_mul_inner (b i:P) (b j:P)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [X,Matrix.transpose_apply,Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
    rw [real_inner_comm (e k) (b i:P)]
  have hv : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def,OrthonormalBasis.coe_toBasis,e.volume_parallelepiped,ENNReal.toReal_one]
  rw [discr_det hp b,hm,Matrix.det_mul,Matrix.det_transpose,abs_mul,
    D,ZLattice.covolume_eq_det_mul_measureReal _ _ b e.toBasis,hv,mul_one,Basis.det_apply,sq]
  rfl

theorem Rational.perp_D (hp : Rational P) : D Pᗮ = D P := by
  apply (sq_eq_sq₀ hp.perp.pos.le hp.pos.le).mp
  rw [←hp.discr,←hp.perp.discr,discriminant,discriminant,
    Submodule.orthogonal_orthogonal,sup_comm]

theorem Rational.one_le (hp : Rational P) : 1 ≤ D P := by
  have hi : 0 < (discriminant P : ℝ) := by rw [hp.discr]; exact sq_pos_of_pos hp.pos
  have hn : 1 ≤ (discriminant P : ℝ) := by
    exact_mod_cast (show 1 ≤ discriminant P from Nat.succ_le_of_lt (Nat.cast_pos.mp hi))
  rw [hp.discr] at hn
  nlinarith [hp.pos]

end Biclique

end

/-! The full-rank terms in the bipartite count. The rank sum is nine
precisely when the second span equals the perpendicular of the first.
The greedy-basis majorant justifies the sum over rational planes. -/

@[expose] public noncomputable section

open Set Module Submodule Filter
open scoped Classical Topology

namespace Biclique

variable {a b : ℕ}

theorem perp_rank {P : Plane} (h : finrank ℝ P = a) (he : a+b=9) :
    finrank ℝ Pᗮ = b := by
  have h' := P.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin,h] at h'
  exact Nat.add_left_cancel (h'.trans he.symm)

/-- Exact partition by one rational plane at complementary ranks. -/
theorem level_full (he : a+b=9) (B : ℝ) :
    HasSum (fun P : Planes a => T P.val B * T (P.valᗮ) B)
      ((level (a,b) B).card:ℝ) := by
  let F (P : Planes a) := spanning P.val B ×ˢ spanning (P.valᗮ) B
  have sub (P : Planes a) : F P ⊆ level (a,b) B := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hx,ex⟩ := mem_spanning.mp h₁
    obtain ⟨hy,ey⟩ := mem_spanning.mp h₂
    have hi : incident z.1 z.2 := (incident_iff _ _).mpr (by rw [ex,ey])
    refine Finset.mem_filter.mpr ⟨mem_bicliques.mpr
      ⟨⟨tuples_mono le_top B hx,tuples_mono le_top B hy⟩,hi⟩,?_⟩
    rw [ranks,ex,ey]
    exact Prod.ext P.property.2 (perp_rank P.property.2 he)
  have part (z : Row × Row) (hz : z ∈ level (a,b) B) : ∃! P, z ∈ F P := by
    obtain ⟨hz,eq⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨hx,hy⟩,hi⟩ := mem_bicliques.mp hz
    have ha : finrank ℝ (carrier z.1) = a := congrArg Prod.fst eq
    have hb : finrank ℝ (carrier z.2) = b := congrArg Prod.snd eq
    have ep := Submodule.eq_of_le_of_finrank_eq ((incident_iff _ _).mp hi)
      (hb.trans (perp_rank ha he).symm)
    refine ⟨⟨carrier z.1, rational_carrier hx, ha⟩,
      Finset.mem_product.mpr ⟨in_carrier hx,?_⟩,fun Q hQ =>
      Subtype.ext (mem_spanning.mp (Finset.mem_product.mp hQ).1).2.symm⟩
    change z.2 ∈ spanning (carrier z.1)ᗮ B
    rw [←ep]
    exact in_carrier hy
  simpa only [F,Finset.card_product,Nat.cast_mul,T] using
    card_partition (level (a,b) B) F sub part

/-- Summability follows already from the fixed-plane ten-tuple limit. -/
theorem inverse_tenth_summable (ha : 2 ≤ a) :
    Summable (fun P : Planes a => (D P.val ^ 10)⁻¹) := by
  have h : Summable (fun P : Planes a => (coeffLine a / D P.val)^10) := by
    apply payment_summable.of_nonneg_of_le
    · intro P
      exact pow_nonneg (div_nonneg (coeffLine_pos a).le P.property.1.pos.le) _
    · intro P
      apply le_of_tendsto (T_density ha P.property.1 P.property.2)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
      exact (div_le_iff₀ (by positivity)).mpr (T_bound P hB.le)
  apply (h.mul_left (coeffLine a ^ 10)⁻¹).congr
  intro P
  rw [div_pow,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (coeffLine_pos a).ne'),
    one_mul]

theorem inverse_twentieth_summable (ha : 2 ≤ a) :
    Summable (fun P : Planes a => (D P.val ^ 20)⁻¹) :=
  (inverse_tenth_summable ha).of_nonneg_of_le
    (fun P => inv_nonneg.mpr (pow_nonneg P.property.1.pos.le _))
    (fun P => inv_anti₀ (pow_pos P.property.1.pos _)
      (pow_le_pow_right₀ P.property.1.one_le (by decide)))

/-- The contribution to the leading constant from one ordered pair of ranks. -/
def term (a : ℕ) := (coeffLine a * coeffLine (9-a))^10 *
  ∑' P : Planes a, (D P.val^20)⁻¹

def constant := ∑ a ∈ Finset.Icc 2 7, term a

theorem level_density (he : a+b=9) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Tendsto (fun B : ℝ => ((level (a,b) B).card:ℝ)/B^90) atTop (𝓝 (term a)) := by
  let F (B : ℝ) (P : Planes a) := T P.val B * T (P.valᗮ) B / B^90
  let G (P : Planes a) := (coeffLine a * coeffLine b)^10 * (D P.val ^ 20)⁻¹
  have exp (B : ℝ) : B^90 = B^(a*10)*B^(b*10) := by rw [←pow_add, ← Nat.add_mul,he]
  have lim (P : Planes a) : Tendsto (fun B => F B P) atTop (𝓝 (G P)) := by
    have h := (T_density ha P.property.1 P.property.2).mul
      (T_density hb P.property.1.perp (perp_rank P.property.2 he))
    have hg : G P = (coeffLine a / D P.val)^10 * (coeffLine b / D (P.valᗮ))^10 := by
      unfold G
      rw [P.property.1.perp_D,←mul_pow,div_mul_div_comm,div_pow,←sq,←pow_mul,div_eq_mul_inv]
    rw [hg]
    simpa only [F,exp,div_mul_div_comm] using! h
  have bound : ∀ᶠ B : ℝ in atTop, ∀ P : Planes a,
      ‖F B P‖ ≤ payment P * ((2:ℝ)^42)^b := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB P
    let Q : Planes b := ⟨P.valᗮ,P.property.1.perp,perp_rank P.property.2 he⟩
    have h₂ : payment Q ≤ ((2:ℝ)^42)^b :=
      (payment_summable.le_tsum Q (fun _ _ => payment_nonneg _)).trans payment_total
    have ht := (T_bound Q hB.le).trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
      (mul_nonneg (T_nonneg _ _) (T_nonneg _ _)) (by positivity))]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [exp,mul_mul_mul_comm]
    exact mul_le_mul (T_bound P hB.le) ht (T_nonneg _ _) (mul_nonneg (payment_nonneg _) (by positivity))
  have h := tendsto_tsum_of_dominated_convergence (f:=F) (g:=G)
    (payment_summable.mul_right (((2:ℝ)^42)^b)) lim bound
  have he' : 9-a = b := by omega
  simp only [G,F,tsum_mul_left,tsum_div_const,(level_full he _).tsum_eq] at h
  simpa only [term,he'] using h

/-- A coordinate plane witnesses strict positivity at every contributing rank. -/
theorem term_pos (ha : 2 ≤ a) (hu : a ≤ 7) : 0 < term a := by
  let e : Fin a → Fin 9 := Fin.castLE (show a ≤ 9 by omega)
  have hi : Function.Injective e := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) h)
  let v := axes ∘ e
  have hr : Rational (span ℝ (Set.range v)) := by
    apply rational_span
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨e i,rfl⟩
  have hd : finrank ℝ (span ℝ (Set.range v)) = a :=
    (finrank_span_eq_card (axes.linearIndependent.comp e hi)).trans (Fintype.card_fin _)
  let P : Planes a := ⟨_,hr,hd⟩
  refine mul_pos (pow_pos (mul_pos (coeffLine_pos _) (coeffLine_pos _)) _) ?_
  exact (inv_pos.mpr (pow_pos P.property.1.pos 20)).trans_le
    ((inverse_twentieth_summable ha).le_tsum P fun Q _ =>
      inv_nonneg.mpr (pow_nonneg Q.property.1.pos.le _))

theorem constant_pos : 0 < constant :=
  Finset.sum_pos (fun _ h => term_pos (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2)
    ⟨2,Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩⟩

/-- The general bipartite counting asymptotic. -/
theorem asymptotic : Tendsto (fun B : ℝ => C B / B^90) atTop (𝓝 constant) := by
  let g (p : ℕ × ℕ) := if p.1 + p.2 = 9 then term p.1 else 0
  have eq : ∑ p ∈ allowed, g p = constant := by
    unfold g constant
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun p _ => p.1)
    · intro p h
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp h
      obtain ⟨ha,hb,_⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨ha,by omega⟩
    · intro p hp q hq he
      have := (Finset.mem_filter.mp hp).2
      have := (Finset.mem_filter.mp hq).2
      exact Prod.ext he (by omega)
    · intro d hd
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hd
      refine ⟨(d,9-d),?_,rfl⟩
      simp only [allowed,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      omega
    · exact fun _ _ => rfl
  have hh (p : ℕ × ℕ) (hp : p ∈ allowed) :
      Tendsto (fun B : ℝ => ((level p B).card:ℝ)/B^90) atTop (𝓝 (g p)) := by
    obtain ⟨ha,hb,hs⟩ := (Finset.mem_filter.mp hp).2
    unfold g
    split
    · exact level_density (by omega) ha hb
    · exact level_negligible (by omega)
  simp only [C_eq,Finset.sum_div,←eq]
  exact tendsto_finsetSum allowed hh

/-- Lemma bipcount: the uniform and asymptotic estimates, including
absolute convergence of all the positive inner series. -/
theorem bipcount :
    (∀ B : ℝ, 1 ≤ B → C B < 10^400 * B^90) ∧
    (∀ d ∈ Finset.Icc 2 7, Summable (fun P : Planes d => (D P.val ^ 20)⁻¹)) ∧
    0 < constant ∧
    Tendsto (fun B : ℝ => C B / (constant * B^90)) atTop (𝓝 1) := by
  refine ⟨fun _ => upper, fun _ h => inverse_twentieth_summable (Finset.mem_Icc.mp h).1,
    constant_pos, ?_⟩
  have h := asymptotic.div_const constant
  rw [div_self constant_pos.ne'] at h
  refine h.congr (fun B => ?_)
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end Biclique
