module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Diameter graphs and finite Borsuk numbers

An overlapping cover by m small sets gives a coloring by choosing
one set at each point. Conversely the color classes give a disjoint
cover. Finiteness is used to make the improvement in diameter strict.
For a uniform bound, normalize into the closed unit ball and use one
fixed finite family of open balls of radius one third.
-/
@[expose] public noncomputable section
namespace FiniteBorsuk.FiniteDiameter
open Metric Set

variable {X : Type*} [MetricSpace X] {S T : Set X} {m : ℕ}

theorem small_iff (hs : S.Finite) (hd : 0 < diam S) (ht : T ⊆ S) :
    diam T < diam S ↔ ∀ x ∈ T, ∀ y ∈ T, dist x y ≠ diam S := by
  have ft := hs.subset ht
  constructor
  · intro h x hx y hy
    exact ((dist_le_diam_of_mem ft.isBounded hx hy).trans_lt h).ne
  intro h
  rcases T.eq_empty_or_nonempty with rfl | he
  · rwa [diam_empty]
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hp⟩ := Set.exists_max_image (T ×ˢ T)
    (fun p => dist p.1 p.2) (ft.prod ft) (he.prod he)
  have le : diam T ≤ dist u v :=
    diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy => hp (x,y) ⟨hx,hy⟩)
  exact le.trans_lt (lt_of_le_of_ne
    (dist_le_diam_of_mem hs.isBounded (ht hu) (ht hv)) (h u hu v hv))

def graph (S : Set X) (hd : 0 < diam S) : SimpleGraph S where
  Adj x y := dist x.val y.val = diam S
  symm := ⟨fun _ _ h => (dist_comm _ _).trans h⟩
  loopless := ⟨fun _ h => hd.ne ((dist_self _).symm.trans h)⟩

def Cover (S : Set X) (P : Fin m → Set X) : Prop :=
  (⋃ i, P i) = S ∧ ∀ i, diam (P i) < diam S

def Partition (S : Set X) (P : Fin m → Set X) : Prop :=
  Cover S P ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

theorem of_cover (hs : S.Finite) (hd : 0 < diam S)
    {P : Fin m → Set X} (h : Cover S P) : (graph S hd).Colorable m := by
  have sub i : P i ⊆ S := h.1 ▸ subset_iUnion P i
  have choose (x : S) : ∃ i, x.val ∈ P i := mem_iUnion.mp (h.1.symm ▸ x.property)
  choose c hc using choose
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y e he
  exact (small_iff hs hd (sub (c x))).mp (h.2 _) x (hc x) y (he.symm ▸ hc y) e

theorem to_partition (hs : S.Finite) (hd : 0 < diam S)
    (h : (graph S hd).Colorable m) : ∃ P : Fin m → Set X, Partition S P := by
  obtain ⟨c⟩ := h
  let P := fun i => {x : X | ∃ hx : x ∈ S, c ⟨x,hx⟩ = i}
  have sub i : P i ⊆ S := fun _ hx => hx.choose
  refine ⟨P,⟨Subset.antisymm (iUnion_subset sub) ?_,?_⟩,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨_,hx,rfl⟩
  · intro i
    apply (small_iff hs hd (sub i)).mpr
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ e
    exact c.valid (show (graph S hd).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (hx'.trans hy'.symm)
  · intro i j h
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hi⟩ ⟨_,hj⟩
    exact h (hi.symm.trans hj)

theorem cover_iff (hs : S.Finite) (hd : 0 < diam S) :
    (∃ P : Fin m → Set X, Cover S P) ↔ (graph S hd).Colorable m := by
  refine ⟨fun ⟨_,hp⟩ => of_cover hs hd hp,fun h => ?_⟩
  obtain ⟨P,hp,_⟩ := to_partition hs hd h
  exact ⟨P,hp⟩

def minimum (S : Set X) (hd : 0 < diam S) := (graph S hd).chromaticNumber.toNat

theorem minimum_cover (hs : S.Finite) (hd : 0 < diam S) :
    IsLeast {m : ℕ | ∃ P : Fin m → Set X, Cover S P} (minimum S hd) := by
  let _ := hs.fintype
  refine ⟨(cover_iff hs hd).mpr (SimpleGraph.colorable_chromaticNumber_of_fintype _),?_⟩
  intro m h
  exact ENat.toNat_le_of_le_natCast
    (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ((cover_iff hs hd).mp h))

theorem minimum_partition (hs : S.Finite) (hd : 0 < diam S) :
    IsLeast {m : ℕ | ∃ P : Fin m → Set X, Partition S P} (minimum S hd) := by
  have hm := minimum_cover hs hd
  refine ⟨to_partition hs hd ((cover_iff hs hd).mp hm.1),?_⟩
  rintro n ⟨P,hp,_⟩
  exact hm.2 ⟨P,hp⟩

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def values (d : ℕ) : Set ℕ :=
  {k | ∃ S : Set (Space d), S.Finite ∧ ∃ h : 0 < diam S, minimum S h = k}

theorem bounded (d : ℕ) : BddAbove (values d) := by
  obtain ⟨U,_,hu,hcover⟩ := (isCompact_closedBall (0 : Space d) 1).finite_cover_balls
    (show (0:ℝ) < 1/3 by norm_num)
  let _ := hu.fintype
  refine ⟨Fintype.card U,?_⟩
  rintro _ ⟨S,hs,hd,rfl⟩
  obtain ⟨z,hz⟩ : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,diam_empty] at hd
    exact hd.false
  let f := fun x : S => (diam S)⁻¹ • (x.val-z)
  have choose (x : S) : ∃ a : U, dist (f x) a.val < 1/3 := by
    have h : f x ∈ closedBall 0 1 := by
      rw [mem_closedBall,dist_zero_right]
      unfold f
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),← dist_eq_norm,
        inv_mul_le_iff₀ hd,mul_one]
      exact dist_le_diam_of_mem hs.isBounded x.property hz
    obtain ⟨a,ha,e⟩ := mem_iUnion₂.mp (hcover h)
    exact ⟨⟨a,ha⟩,e⟩
  choose c hc using choose
  apply ENat.toNat_le_of_le_natCast
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  refine ⟨SimpleGraph.Coloring.mk ((Fintype.equivFin U) ∘ c) ?_⟩
  intro x y e he
  have eq : c x = c y := (Fintype.equivFin U).injective he
  have unit : dist (f x) (f y) = 1 := by
    unfold f
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le),← dist_eq_norm,
      (show dist x.val y.val = diam S from e),inv_mul_cancel₀ hd.ne']
  have t := dist_triangle_right (f x) (f y) (c x).val
  have u := hc y
  rw [← eq] at u
  linarith only [unit,t,hc x,u]

def bFin (d : ℕ) := sSup (values d)

theorem bFin_greatest {d : ℕ} (hd : 0 < d) : IsGreatest (values d) (bFin d) := by
  have he : (values d).Nonempty := by
    let x : Space d := WithLp.toLp 2 (fun _ => (1:ℝ))
    have h : x ≠ 0 := by
      intro e
      exact one_ne_zero (congrArg (fun y : Space d => y ⟨0,hd⟩) e : (1:ℝ) = 0)
    have hp : 0 < diam ({x,0} : Set (Space d)) := by
      rw [diam_pair]
      exact dist_pos.mpr h
    exact ⟨_,_,(finite_singleton _).insert _,hp,rfl⟩
  exact ⟨Nat.sSup_mem he (bounded d), fun _ hk => le_csSup (bounded d) hk⟩

end FiniteBorsuk.FiniteDiameter
