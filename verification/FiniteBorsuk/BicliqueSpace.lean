module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Rational planes in real Euclidean nine-space. A plane is rational
when its integral points span it. We keep the ambient integer grid
fixed so that a generating set identifies its plane without coordinates. -/

@[expose] public noncomputable section

open Set Module Submodule Metric MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Biclique

abbrev E := EuclideanSpace ℝ (Fin 9)
abbrev Plane := Submodule ℝ E
abbrev axes := (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis
abbrev grid := span ℤ (Set.range axes)

theorem mem_grid {x : E} : x ∈ grid ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  rw [grid, Basis.mem_span_iff_repr_mem]
  rfl

theorem separated {x : E} (hx : x ∈ grid) (hne : x ≠ 0) : 1 ≤ ‖x‖ := by
  have : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (by ext i; exact h i)
  obtain ⟨i,hi⟩ := this
  obtain ⟨n,hn⟩ := mem_grid.mp hx i
  have h : n ≠ 0 := by intro he; apply hi; rw [← hn, he, Int.cast_zero]
  refine le_trans ?_ (PiLp.norm_apply_le x i)
  rw [← hn, Real.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem grid_finite (R : ℝ) : {x : E | x ∈ grid ∧ ‖x‖ ≤ R}.Finite := by
  have h := ZSpan.setFinite_inter axes (isBounded_closedBall (x := (0:E)) (r := R))
  exact h.subset fun x hx => ⟨by simpa only [mem_closedBall,dist_zero_right] using hx.2, hx.1⟩

theorem shortest {s : Set E} (hs : s ⊆ grid) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ‖x‖ ≤ ‖y‖ := by
  obtain ⟨a,ha⟩ := hne
  let t := {x : E | x ∈ s ∧ ‖x‖ ≤ ‖a‖}
  have h : t.Finite := (grid_finite ‖a‖).subset fun _ hx => ⟨hs hx.1,hx.2⟩
  obtain ⟨x,hx,hm⟩ := t.exists_min_image norm h ⟨a,ha,le_rfl⟩
  refine ⟨x,hx.1,fun y hy => ?_⟩
  rcases le_total ‖y‖ ‖a‖ with hy'|hy'
  · exact hm y ⟨hy,hy'⟩
  · exact hx.2.trans hy'

def lattice (P : Plane) := ZLattice.comap ℝ grid P.subtype

instance (P : Plane) : DiscreteTopology (lattice P) :=
  ZLattice.comap_discreteTopology ℝ grid (e := P.subtype) continuous_subtype_val P.subtype_injective

@[simp] theorem mem_lattice {P : Plane} {x : P} :
    x ∈ lattice P ↔ (x:E) ∈ grid := Iff.rfl

def Rational (P : Plane) : Prop := span ℝ ({x : E | x ∈ grid ∧ x ∈ P}) = P

theorem rational_span {s : Set E} (hs : s ⊆ grid) : Rational (span ℝ s) := by
  exact le_antisymm (span_le.mpr fun _ h => h.2)
    (span_mono fun _ h => ⟨hs h, subset_span h⟩)

theorem Rational.isZLattice {P : Plane} (h : Rational P) : IsZLattice ℝ (lattice P) := by
  constructor
  apply Submodule.map_injective_of_injective P.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, P.range_subtype]
  have eq : P.subtype '' (lattice P : Set P) = {x : E | x ∈ grid ∧ x ∈ P} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  rw [eq]
  exact h

/-- The rational Grassmannian, with the dimension fixed. -/
abbrev Planes (d : ℕ) := {P : Plane // Rational P ∧ finrank ℝ P = d}

def D (P : Plane) : ℝ := ZLattice.covolume (lattice P) volume

theorem Rational.pos {P : Plane} (h : Rational P) : 0 < D P := by
  let _ := h.isZLattice
  exact ZLattice.covolume_pos _ _

/-! Greedy representatives for all length thresholds at once. No
integral basis reduction is required for the eventual majorant. -/

def short (s : Finset E) (r : ℝ) := s.filter (fun x => ‖x‖ ≤ r)

@[simp] theorem mem_short {x : E} {s : Finset E} {r : ℝ} :
    x ∈ short s r ↔ x ∈ s ∧ ‖x‖ ≤ r := Finset.mem_filter

structure Greedy (P : Plane) (s : Finset E) : Prop where
  good : ∀ x ∈ s, x ∈ grid ∧ x ∈ P ∧ x ≠ 0
  rank : finrank ℝ (span ℝ (s : Set E)) = s.card
  ordered : ∀ x ∈ grid, x ∈ P → x ∉ span ℝ (s : Set E) → ∀ y ∈ s, ‖y‖ ≤ ‖x‖
  minimal : ∀ x ∈ grid, x ∈ span ℝ (s : Set E) → x ∈ span ℝ (short s ‖x‖ : Set E)

variable {P : Plane} {s : Finset E}

theorem Greedy.le (h : Greedy P s) : span ℝ (s : Set E) ≤ P :=
  span_le.mpr (fun _ hx => (h.good _ hx).2.1)

theorem Greedy.extend (h : Greedy P s) (hp : Rational P) (lt : s.card < finrank ℝ P) :
    ∃ t, Greedy P t ∧ t.card = s.card + 1 := by
  let U := span ℝ (s : Set E)
  let F := {x : E | x ∈ grid ∧ x ∈ P ∧ x ∉ U}
  have hf : F.Nonempty := by
    by_contra he
    have sub : P ≤ U := by
      conv_lhs => rw [← show span ℝ _ = P from hp]
      exact span_le.mpr fun x hx => Classical.byContradiction fun h' => he ⟨x,hx.1,hx.2,h'⟩
    have hs : finrank ℝ P ≤ finrank ℝ U := finrank_mono sub
    exact lt.not_ge (hs.trans_eq h.rank)
  obtain ⟨v,hv,least⟩ := shortest (s := F) (fun _ hx => hx.1) hf
  have ne : v ∉ s := fun hv' => hv.2.2 (subset_span hv')
  refine ⟨insert v s, ⟨?_,?_,?_,?_⟩,Finset.card_insert_of_notMem ne⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hv.1,hv.2.1,fun eq => hv.2.2 (eq ▸ U.zero_mem)⟩
    · exact h.good _ hx
  · rw [Finset.coe_insert, span_insert, sup_comm, finrank_sup_span_singleton hv.2.2,
      h.rank, Finset.card_insert_of_notMem ne]
  · intro x hx xp xout y hy
    have xout' : x ∉ U := fun hu => xout (span_mono
      (show (s : Set E) ⊆ (↑(insert v s : Finset E) : Set E) from fun _ hz =>
        Finset.mem_insert_of_mem hz) hu)
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact least x ⟨hx,xp,xout'⟩
    · exact h.ordered x hx xp xout' y hy
  · intro x hx hx'
    have sub : (short s ‖x‖ : Set E) ⊆ short (insert v s) ‖x‖ := by
      intro y hy
      exact mem_short.mpr ⟨Finset.mem_insert_of_mem (mem_short.mp hy).1,(mem_short.mp hy).2⟩
    by_cases hu : x ∈ U
    · exact span_mono sub (h.minimal x hx hu)
    have hxp : x ∈ P := by
      have hh : span ℝ ((insert v s : Finset E) : Set E) ≤ P := by
        rw [Finset.coe_insert,span_insert]
        exact sup_le ((span_singleton_le_iff_mem _ _).mpr hv.2.1) h.le
      exact hh hx'
    have vle := least x ⟨hx,hxp,hu⟩
    suffices hle : span ℝ ((insert v s : Finset E) : Set E) ≤
        span ℝ (short (insert v s) ‖x‖ : Set E) from hle hx'
    rw [Finset.coe_insert,span_insert]
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (subset_span
      (mem_short.mpr ⟨Finset.mem_insert_self _ _,vle⟩))) ?_
    refine span_le.mpr fun y hy => ?_
    exact subset_span (mem_short.mpr ⟨Finset.mem_insert_of_mem hy,h.ordered x hx hxp hu y hy⟩)

theorem Rational.greedy (hp : Rational P) :
    ∃ s, Greedy P s ∧ span ℝ (s : Set E) = P := by
  have ex (i : ℕ) (hi : i ≤ finrank ℝ P) : ∃ s, Greedy P s ∧ s.card = i := by
    induction i with
    | zero =>
      refine ⟨∅,⟨by simp,by simp,by simp,?_⟩,rfl⟩
      intro x _ hx
      simpa [short] using hx
    | succ i ih =>
      obtain ⟨s,hs,hcard⟩ := ih (by omega)
      obtain ⟨t,ht,hcard'⟩ := hs.extend hp (by omega)
      exact ⟨t,ht,by omega⟩
  obtain ⟨s,h,hcard⟩ := ex (finrank ℝ P) le_rfl
  exact ⟨s,h,Submodule.eq_of_le_of_finrank_eq h.le (h.rank.trans hcard)⟩

/-- Fix a greedy basis for each rational plane. -/
def basisSet {d : ℕ} (P : Planes d) := P.property.1.greedy.choose

theorem basisSet_spec {d : ℕ} (P : Planes d) :
    Greedy P.val (basisSet P) ∧ span ℝ (basisSet P : Set E) = P.val :=
  P.property.1.greedy.choose_spec

theorem basisSet_card {d : ℕ} (P : Planes d) : (basisSet P).card = d := by
  rw [← (basisSet_spec P).1.rank, (basisSet_spec P).2, P.property.2]

end Biclique

end

/-! A dyadic count in rational planes. At each scale the parity classes
of the differences of the points cost at most two choices per active
generator. Halving each class then gives the previous scale. -/

@[expose] public noncomputable section

open Set Module Submodule
open scoped Classical

namespace Biclique

private theorem parity {U : Plane} (hr : Rational U) :
    ∃ c : E → Fin (2^(finrank ℝ U)), ∀ x ∈ grid, x ∈ U →
      ∀ y ∈ grid, y ∈ U → c x = c y → (1/2 : ℝ) • (x-y) ∈ grid := by
  let _ := hr.isZLattice
  let ι := Free.ChooseBasisIndex ℤ (lattice U)
  let b := Free.chooseBasis ℤ (lattice U)
  let e : (ι → Fin 2) ≃ Fin (2^(finrank ℝ U)) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, ← ZLattice.rank ℝ (lattice U)]
    exact congrArg (fun n => 2^n) (finrank_eq_card_chooseBasisIndex ℤ (lattice U)).symm)
  let c (u : lattice U) : ι → Fin 2 :=
    fun i => ⟨(b.equivFun u i % 2).toNat,by omega⟩
  let tag (x : E) := if h : x ∈ grid ∧ x ∈ U then c ⟨⟨x,h.2⟩,h.1⟩ else fun _ => 0
  refine ⟨e ∘ tag,?_⟩
  intro x hx xu y hy yu he
  let X : lattice U := ⟨⟨x,xu⟩,hx⟩
  let Y : lattice U := ⟨⟨y,yu⟩,hy⟩
  have eq : c X = c Y := by
    have h := e.injective he
    simpa only [tag,dite_eq_left (And.intro hx xu),dite_eq_left (And.intro hy yu)] using h
  let Z := b.equivFun.symm (fun i => (b.equivFun X i - b.equivFun Y i) / 2)
  have h : X-Y = (2 : ℤ) • Z := by
    apply b.equivFun.injective
    ext i
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      show b.equivFun Z = _ from b.equivFun.apply_symm_apply _]
    have hh := congrArg Fin.val (congrFun eq i)
    simp only [c] at hh
    dsimp only
    omega
  have hv : x-y = (2:ℝ) • ((Z:U) : E) := by
    have h' := congrArg (fun u : lattice U => ((u:U):E)) h
    change x-y = (2:ℤ) • ((Z:U) : E) at h'
    rw [← Int.cast_smul_eq_zsmul ℝ] at h'
    simpa using h'
  rw [hv,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]
  exact Z.property

def pack (s : Finset E) (R : ℝ) := ∏ v ∈ s, max 1 (2*R/‖v‖)

theorem pack_one (s : Finset E) (R : ℝ) : 1 ≤ pack s R :=
  Finset.one_le_prod₀ (fun _ _ => le_max_left _ _)

private theorem scale {P : Plane} {s : Finset E} (h : Greedy P s) (R : ℝ) (hR : 0 ≤ R) :
    (2 : ℝ)^(short s R).card * pack s (R/2) ≤ pack s R := by
  unfold pack
  rw [← Finset.prod_const, short, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    split <;> positivity
  intro i hi
  have hn := separated (h.good i hi).1 (h.good i hi).2.2
  have hn' : 0 < ‖i‖ := by linarith
  rw [show 2*(R/2) = R by ring]
  split
  · rename_i h'
    rw [max_eq_right ((one_le_div hn').mpr h'), ← mul_div_assoc]
    exact le_max_right _ _
  · rw [one_mul]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hn'.le)

structure Cluster (P : Plane) (a : Finset E) (R : ℝ) : Prop where
  integral : ∀ x ∈ a, x ∈ grid
  plane : ∀ x ∈ a, x ∈ P
  diam : ∀ x ∈ a, ∀ y ∈ a, ‖x-y‖ ≤ R

variable {P : Plane} {s a : Finset E} {R : ℝ}

private theorem tags (h : Greedy P s) (sp : span ℝ (s : Set E) = P)
    (ha : Cluster P a R) :
    ∃ c : E → Fin (2^(finrank ℝ (span ℝ (short s R : Set E)))),
      ∀ x ∈ a, ∀ y ∈ a, c x = c y → (1/2:ℝ) • (x-y) ∈ grid := by
  let U := span ℝ (short s R : Set E)
  have hu : Rational U :=
    rational_span (fun _ hx => (h.good _ (mem_short.mp hx).1).1)
  obtain ⟨c,hc⟩ := parity hu
  rcases a.eq_empty_or_nonempty with he|⟨w,hw⟩
  · exact ⟨c,by simp [he]⟩
  have hg (x) (hx : x ∈ a) : x-w ∈ grid := grid.sub_mem (ha.integral x hx) (ha.integral w hw)
  have hor (x) (hx : x ∈ a) : x-w ∈ U := by
    have hsub : (short s ‖x-w‖ : Set E) ⊆ short s R :=
      fun _ hz => mem_short.mpr ⟨(mem_short.mp hz).1,(mem_short.mp hz).2.trans (ha.diam x hx w hw)⟩
    exact span_mono hsub (h.minimal (x-w) (hg x hx) (by
      rw [sp]; exact P.sub_mem (ha.plane x hx) (ha.plane w hw)))
  refine ⟨fun x => c (x-w),?_⟩
  intro x hx y hy he
  simpa using hc (x-w) (hg x hx) (hor x hx) (y-w) (hg y hy) (hor y hy) he

private theorem halve (ha : Cluster P a R)
    (half : ∀ x ∈ a, ∀ y ∈ a, (1/2:ℝ) • (x-y) ∈ grid) :
    ∃ t, Cluster P t (R/2) ∧ t.card = a.card := by
  rcases a.eq_empty_or_nonempty with he|⟨w,hw⟩
  · exact ⟨a,⟨ha.integral,ha.plane,by simp [he]⟩,rfl⟩
  let f (x : E) := (1/2:ℝ) • (x-w)
  have hi : Function.Injective f := by
    intro x y h
    exact sub_left_inj.mp (smul_right_injective E (by norm_num : (1/2:ℝ) ≠ 0) h)
  refine ⟨a.image f,⟨?_,?_,?_⟩,Finset.card_image_of_injective _ hi⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact half x hx w hw
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact P.smul_mem _ (P.sub_mem (ha.plane x hx) (ha.plane w hw))
  · intro z hz u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    unfold f
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith only [ha.diam x hx y hy]

theorem packing (h : Greedy P s) (sp : span ℝ (s : Set E) = P)
    (hR : 0 ≤ R) (ha : Cluster P a R) :
    (a.card:ℝ) ≤ pack s R := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  induction n generalizing R a with
  | zero =>
    rw [pow_zero] at hn
    have hc : a.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hne
      exact ((ha.diam x hx y hy).trans_lt hn).not_ge (separated
        (grid.sub_mem (ha.integral x hx) (ha.integral y hy)) (sub_ne_zero.mpr hne))
    exact (show (a.card:ℝ) ≤ 1 by exact_mod_cast hc).trans (pack_one s R)
  | succ n ih =>
    let U := span ℝ (short s R : Set E)
    obtain ⟨c,hc⟩ := tags h sp ha
    have rank : finrank ℝ U ≤ (short s R).card := by
      simpa [U] using finrank_span_le_card (R := ℝ) (short s R : Set E)
    have hf (i : Fin (2^(finrank ℝ U))) : ((a.filter (fun x => c x = i)).card:ℝ) ≤ pack s (R/2) := by
      let t := a.filter fun x => c x = i
      have sub := Finset.filter_subset (fun x => c x = i) a
      have h' : Cluster P t R := ⟨fun x hx => ha.integral x (sub hx),
        fun x hx => ha.plane x (sub hx),fun x hx y hy => ha.diam x (sub hx) y (sub hy)⟩
      obtain ⟨t',ht',eq⟩ := halve h' (fun x hx y hy => hc x (sub hx) y (sub hy)
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
      change (t.card:ℝ) ≤ _
      rw [← eq]
      exact ih (by positivity) ht' (by rw [pow_succ] at hn; linarith)
    have he := Finset.card_eq_sum_card_fiberwise (f := c) (s := a) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [he, Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) rank)
      (zero_le_one.trans (pack_one s _))).trans (scale h R hR)

end Biclique

end

/-! Summability of the greedy spanning codes. Each admissible ordered
ten-tuple pays ten powers of each of the lengths of its generators. -/

@[expose] public noncomputable section

open Set Module Submodule
open scoped Classical

namespace Biclique

private theorem box_count (s : Finset E) (r : ℕ) (hr : 0 < r)
    (hs : ∀ x ∈ s, x ∈ grid ∧ ‖x‖ ≤ 2*r) : s.card ≤ (5*r)^9 := by
  let J := Finset.Icc (-(2*r : ℤ)) (2*r)
  let f (x : E) (i : Fin 9) := ⌊x i⌋
  have repr (x : E) (hx : x ∈ s) (i : Fin 9) : (f x i : ℝ) = x i := by
    obtain ⟨n,hn⟩ := mem_grid.mp (hs x hx).1 i
    simp only [f,← hn,Int.floor_intCast]
  have maps : MapsTo f s (Fintype.piFinset (fun _ : Fin 9 => J)) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hb : |(f x i : ℝ)| ≤ 2*r := by
      rw [repr x hx i,← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (hs x hx).2
    apply Finset.mem_Icc.mpr
    exact_mod_cast abs_le.mp hb
  have hi : InjOn f s := by
    intro x hx y hy eq
    ext i
    exact (repr x hx i).symm.trans ((congrArg Int.cast (congrFun eq i)).trans (repr y hy i))
  refine (Finset.card_le_card_of_injOn _ maps hi).trans ?_
  rw [Fintype.card_piFinset_const]
  apply Nat.pow_le_pow_left
  unfold J
  rw [Int.card_Icc]
  omega

def weight (x : E) := (‖x‖^10)⁻¹

theorem weight_nonneg (x : E) : 0 ≤ weight x := by unfold weight; positivity

theorem weight_sum (s : Finset E) (hs : ∀ x ∈ s, x ∈ grid ∧ x ≠ 0) :
    ∑ x ∈ s, weight x ≤ (2:ℝ)^22 := by
  have bdd (n : ℕ) (t : Finset E) (ht : t ⊆ s) (h : ∀ x ∈ t, ‖x‖ < (2:ℝ)^n) :
      ∑ x ∈ t, weight x ≤ 2*5^9*(1 - (2^n:ℝ)⁻¹) := by
    induction n generalizing t with
    | zero =>
      have he : t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hi := h x hx
        rw [pow_zero] at hi
        exact hi.not_ge (separated (hs x (ht hx)).1 (hs x (ht hx)).2)
      simp [he]
    | succ n ih =>
      let low := t.filter (fun x => ‖x‖ < (2:ℝ)^n)
      let high := t.filter (fun x => ¬‖x‖ < (2:ℝ)^n)
      have hl := ih low ((Finset.filter_subset _ _).trans ht)
        (fun _ hx => (Finset.mem_filter.mp hx).2)
      have hc : (high.card:ℝ) ≤ (5*2^n:ℝ)^9 := by
        have hh := box_count high (2^n) (by positivity) (by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).1
          refine ⟨(hs x (ht hx')).1,?_⟩
          rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm,←pow_succ]
          exact (h x hx').le)
        exact_mod_cast hh
      have hh : ∑ x ∈ high, weight x ≤ 5^9*(2^n:ℝ)⁻¹ := by
        calc
          _ ≤ ∑ _ ∈ high, (((2:ℝ)^n)^10)⁻¹ := by
            refine Finset.sum_le_sum fun x hx => ?_
            exact inv_anti₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) (not_lt.mp (Finset.mem_filter.mp hx).2) 10)
          _ = high.card * (((2:ℝ)^n)^10)⁻¹ := by rw [Finset.sum_const,nsmul_eq_mul]
          _ ≤ (5*2^n:ℝ)^9 * (((2:ℝ)^n)^10)⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by field_simp
      rw [← Finset.sum_filter_add_sum_filter_not t (fun x => ‖x‖ < (2:ℝ)^n)]
      refine (add_le_add hl hh).trans (le_of_eq ?_)
      rw [pow_succ (2:ℝ) n, mul_inv]
      ring
  have hex : ∃ n : ℕ, ∀ x ∈ s, ‖x‖ < (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ x ∈ s, ‖x‖) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,fun _ hx => lt_of_le_of_lt (Finset.single_le_sum (fun x _ => norm_nonneg x) hx) hn⟩
  obtain ⟨n,hn⟩ := hex
  refine (bdd n s (Finset.Subset.refl _) hn).trans ?_
  linarith only [show 0 ≤ (2^n:ℝ)⁻¹ by positivity]

variable {d : ℕ}

def codeEquiv (P : Planes d) : Fin d ≃ basisSet P :=
  (Fintype.equivFinOfCardEq (show Fintype.card (basisSet P) = d by
    rw [Fintype.card_coe,basisSet_card])).symm

def code (P : Planes d) (i : Fin d) : E := codeEquiv P i

theorem code_injective : Function.Injective (code (d := d)) := by
  have recovers (P : Planes d) : span ℝ (Set.range (code P)) = P.val := by
    rw [← (basisSet_spec P).2]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (codeEquiv P i).property
    · intro hx
      obtain ⟨i,hi⟩ := (codeEquiv P).surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  intro P Q he
  exact Subtype.ext (by rw [← recovers P,he,recovers Q])

def cost (P : Planes d) : ℝ := ∏ v ∈ basisSet P, weight v

theorem cost_nonneg (P : Planes d) : 0 ≤ cost P :=
  Finset.prod_nonneg fun _ _ => weight_nonneg _

theorem cost_sum (s : Finset (Planes d)) :
    ∑ P ∈ s, cost P ≤ ((2:ℝ)^22)^d := by
  let t := s.biUnion basisSet
  have ht : ∀ x ∈ t, x ∈ grid ∧ x ≠ 0 := by
    intro x hx
    obtain ⟨P,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨((basisSet_spec P).1.good _ hx).1,((basisSet_spec P).1.good _ hx).2.2⟩
  refine le_trans ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => weight_nonneg _)
    (weight_sum t ht) d)
  have he : (∑ x ∈ t, weight x)^d = ∏ _i : Fin d, ∑ x ∈ t, weight x := by simp
  rw [he, Finset.prod_univ_sum (fun _ : Fin d => t) (fun _ => weight)]
  apply Finset.sum_le_sum_of_injOn code code_injective.injOn
  · intro f hf
    obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_biUnion.mpr ⟨P,hp,(codeEquiv P i).property⟩
  · intro P _
    unfold cost
    rw [← Finset.prod_coe_sort]
    exact (Fintype.prod_equiv (codeEquiv P).symm _ _ (fun i => by simp [code])).le
  · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => weight_nonneg _

theorem cost_summable : Summable (cost (d := d)) :=
  summable_of_sum_le (fun P => cost_nonneg P) cost_sum

theorem cost_bound : ∑' P : Planes d, cost P ≤ ((2:ℝ)^22)^d :=
  cost_summable.tsum_le_of_sum_le cost_sum

end Biclique
