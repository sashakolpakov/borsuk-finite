module

public import FiniteBorsuk.BicliqueVarietyChart

/-! Dense open rational parametrizations, over an arbitrary infinite field.
Rationality and dimension are given by an explicit birational chart, rather
than a scheme-theoretic Krull dimension computation. -/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {r d : ℕ}

theorem open_dense_test {α ι : Type*} {c : α → ι → K} {a s : Set α}
    (h : Irred c a) (hn : s.Nonempty) (hs : s ⊆ a)
    {f : α → K} (hf : Poly c f) (ht : ∀ x ∈ a, x ∈ s ↔ f x ≠ 0) :
    OpenDense c a s := by
  apply h.open_dense hs hn
  refine ⟨fun x hx => hx.1, fun x hx he => ⟨f,hf,?_,?_⟩⟩
  · exact fun y hy => not_ne_iff.mp ((ht y hy.1).not.mp hy.2)
  · exact (ht x hx).mp (by by_contra h; exact he ⟨hx,h⟩)

/-- A birational certificate. The affine side has as many independent
parameters as the cardinality of ι. The projective open is saturated and
the inverse map is independent of all choices of representatives. -/
structure Chart (K : Type*) [Field K] (s : Set (Point K)) (ι : Type) where
  domain : Set (ι → K)
  locus : Set (Point K)
  build : (ι → K) → Point K
  read : Point K → ι → K
  open_domain : OpenDense id Set.univ domain
  open_locus : OpenDense coord s locus
  nonempty : domain.Nonempty
  saturated : Saturated locus
  polynomial : ∀ i, Poly id (fun w => coord (build w) i)
  rational : ∀ i, RatioOn coord locus (fun p => read p i)
  maps : ∀ ⦃w⦄, w ∈ domain → build w ∈ locus
  maps_back : ∀ ⦃p⦄, p ∈ locus → read p ∈ domain
  invariant : ∀ ⦃p q⦄, p ∈ locus → Same p q → read q = read p
  left : ∀ ⦃w⦄, w ∈ domain → read (build w) = w
  right : ∀ ⦃p⦄, p ∈ locus → Same p (build (read p))

def RationalDimension (K : Type*) [Field K] (s : Set (Point K)) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι), Fintype.card ι = n ∧ Nonempty (Chart K s ι)

namespace Plan

variable (T : Plan K r d)

theorem poly_x : PolyMat id T.x :=
  T.B.poly_pack (c := (id : T.Param → T.Param))
    (f := fun (w : T.Param) i => w (.inr (.inl i)))
    (fun i => Poly.axis (c := (id : T.Param → T.Param)) (.inr (.inl i)))

theorem poly_y : PolyMat id T.y :=
  T.D.poly_pack (c := (id : T.Param → T.Param))
    (f := fun (w : T.Param) i => w (.inr (.inr i)))
    (fun i => Poly.axis (c := (id : T.Param → T.Param)) (.inr (.inr i)))

theorem poly_first : PolyMat coord T.first := (PolyMat.const _).mul poly_left

theorem poly_last : PolyMat coord T.last := (PolyMat.const _).mul poly_right

theorem poly_build (i : Index) : Poly id (fun w => coord (T.build w) i) := by
  have ha : PolyMat id T.A := fun i j => Poly.axis (c := (id : T.Param → T.Param)) (.inl (i,j))
  have hg : PolyMat id (fun w => T.F.graph (T.A w)) :=
    fun i j => (Poly.const (T.F.U i j)).add (((PolyMat.const T.F.V).mul ha) i j)
  have hd : PolyMat id (fun w => T.F.dual (T.A w)) :=
    (PolyMat.const _).sub ((PolyMat.const _).mul ha.transpose)
  rcases i with ⟨b,i,j⟩
  cases b
  · exact (hg.mul T.poly_x) i j
  · exact (hd.mul T.poly_y) i j

theorem ratio_read (i : T.Slot) : RatioOn coord T.locus (fun p => T.read p i) := by
  rcases i with ⟨i,j⟩ | (u|v)
  · have hm := poly_left.mul (PolyMat.const (T.B.E (K:=K)))
    have hr := (PolyMat.const T.F.Uᵀ).mul hm
    have hn := ((PolyMat.const T.F.Vᵀ).mul hm).mul hr.adj
    refine ⟨_,_,hn i j,hr.det,fun p hp => ⟨T.pivot_nonzero hp,?_⟩⟩
    change ((T.F.pivot p.1 (T.B.E (K:=K))).det)⁻¹ * _ = _ / _
    rw [div_eq_mul_inv,mul_comm]
    rfl
  · exact ⟨_,_,T.poly_first u.val.1 u.val.2,
      T.poly_first (T.B.lead u.val.2) u.val.2,
      fun p hp => ⟨hp.2.1.2 u.val.2,rfl⟩⟩
  · exact ⟨_,_,T.poly_last v.val.1 v.val.2,
      T.poly_last (T.D.lead v.val.2) v.val.2,
      fun p hp => ⟨hp.2.2.2 v.val.2,rfl⟩⟩

theorem invariant {p q : Point K} (h : p ∈ T.locus) (e : Same p q) : T.read q = T.read p := by
  have he := (T.F.recover h.1 (T.pivot_nonzero h)).1
  have hd := T.pivot_nonzero (T.locus_saturated h e)
  obtain ⟨u,v,hu,hv,hx,hy⟩ := e
  have ha := T.F.slope_unique hd (A := T.F.slope p.1 (T.B.E (K:=K))) (by
    rw [hx,← Matrix.mul_assoc T.F.Uᵀ,← Matrix.mul_assoc,he])
  rw [read,read,ha,first,last,hx,hy,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Block.unpack_scale _ hu,Block.unpack_scale _ hv]
  rfl

theorem domain_dense [Infinite K] : OpenDense id Set.univ T.domain := by
  apply open_dense_test (affine_irred _) ⟨0,T.zero_mem⟩ (Set.subset_univ _)
    ((T.B.poly_test T.poly_x).mul (T.D.poly_test T.poly_y))
  intro w _
  exact (and_congr (T.B.good_iff _) (T.D.good_iff _)).trans mul_ne_zero_iff.symm

theorem locus_dense [Infinite K] : OpenDense coord (W K r) T.locus := by
  have hs := T.size
  apply open_dense_test (w_irred (by omega) ⟨_,T.build_mem 0⟩) ⟨_,T.maps T.zero_mem⟩
    (fun p hp => hp.1) ((T.B.poly_test T.poly_first).mul (T.D.poly_test T.poly_last))
  intro p hp
  change (_ ∧ _ ∧ _) ↔ _
  rw [and_iff_right hp,T.B.good_iff,T.D.good_iff,mul_ne_zero_iff]

def chart [Infinite K] : Chart K (W K r) T.Slot where
  domain := T.domain
  locus := T.locus
  build := T.build
  read := T.read
  open_domain := T.domain_dense
  open_locus := T.locus_dense
  nonempty := ⟨0,T.zero_mem⟩
  saturated := T.locus_saturated
  polynomial := T.poly_build
  rational := T.ratio_read
  maps := fun _ h => T.maps h
  maps_back := fun _ h => T.read_mem h
  invariant := fun _ _ h e => T.invariant h e
  left := fun _ h => T.read_build h
  right := fun _ h => T.build_read h

theorem ranks {p : Point K} (h : p ∈ T.locus) :
    p.1.rank = r ∧ p.2.rank = 9-r := by
  have hs := T.size
  have hx := rank_mul_le_left p.1 (T.B.E (K:=K))
  rw [T.F.pivot_rank (T.pivot_nonzero h)] at hx
  have hd := rank_of_det_ne_zero h.2.2.1
  rw [Fintype.card_fin] at hd
  have hy := (rank_mul_le_left (T.last p) (T.D.E (K:=K))).trans
    (rank_mul_le_right T.F.Vᵀ p.2)
  rw [hd] at hy
  exact ⟨le_antisymm h.1.2.1 hx,le_antisymm h.1.2.2 (by omega)⟩

end Plan

theorem rational_dimension (K : Type*) [Field K] [Infinite K] (hr : 1 ≤ r) (hr' : r ≤ 8) :
    RationalDimension K (W K r) (70 + r*(9-r)) := by
  obtain ⟨T⟩ := Plan.exists_plan K hr hr'
  exact ⟨T.Slot, inferInstance,T.slot_count,⟨T.chart⟩⟩

end Biclique.Variety
