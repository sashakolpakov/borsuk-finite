module

public import FiniteBorsuk.BicliqueVarietyPolynomial

/-! Representatives of the incidence components. We work in the open
set of matrices with nonzero columns. Projective subsets are saturated
for the twenty independent column scalings, and closedness is tested by
pullback to this open set. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {r m n : ℕ}

abbrev Index := Bool × Fin 9 × Fin 10

def coord (p : Point K) (i : Index) := if i.1 then p.2 i.2.1 i.2.2 else p.1 i.2.1 i.2.2

theorem poly_left : PolyMat (coord (K := K)) Prod.fst :=
  fun i j => Poly.axis (false,i,j)

theorem poly_right : PolyMat (coord (K := K)) Prod.snd :=
  fun i j => Poly.axis (true,i,j)

def Same (p q : Point K) : Prop :=
  ∃ u v : Fin 10 → K, (∀ j, u j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
    q.1 = p.1 * diagonal u ∧ q.2 = p.2 * diagonal v

def Saturated (s : Set (Point K)) : Prop :=
  ∀ ⦃p q⦄, p ∈ s → Same p q → q ∈ s

theorem Same.refl (p : Point K) : Same p p :=
  ⟨fun _ => 1, fun _ => 1, by simp, by simp, by simp, by simp⟩

theorem Same.symm {p q : Point K} (h : Same p q) : Same q p := by
  obtain ⟨u,v,hu,hv,hx,hy⟩ := h
  refine ⟨fun j => (u j)⁻¹, fun j => (v j)⁻¹, by simp [hu], by simp [hv], ?_, ?_⟩
  · rw [hx]
    ext i j
    simp [Matrix.mul_diagonal,hu]
  · rw [hy]
    ext i j
    simp [Matrix.mul_diagonal,hv]

theorem Same.trans {p q z : Point K} (h : Same p q) (g : Same q z) : Same p z := by
  obtain ⟨u,v,hu,hv,hx,hy⟩ := h
  obtain ⟨a,b,ha,hb,hl,hr⟩ := g
  refine ⟨fun j => u j * a j, fun j => v j * b j, fun j => mul_ne_zero (hu j) (ha j),
    fun j => mul_ne_zero (hv j) (hb j), ?_, ?_⟩
  · rw [hl,hx]
    ext i j
    simp only [Matrix.mul_diagonal,mul_assoc]
  · rw [hr,hy]
    ext i j
    simp only [Matrix.mul_diagonal,mul_assoc]

theorem valid_scale {X : Mat K m n} (hx : ∀ j, X.col j ≠ 0)
    {u : Fin n → K} (hu : ∀ j, u j ≠ 0) : ∀ j, (X * diagonal u).col j ≠ 0 := by
  intro j
  have e : (X * diagonal u).col j = u j • X.col j := by
    funext i
    simp [Matrix.col,mul_comm]
  rw [e]
  exact smul_ne_zero (hu j) (hx j)

theorem incident_saturated : Saturated (Incident K) := by
  rintro p q ⟨⟨ha,hb⟩,hi⟩ ⟨u,v,hu,hv,hx,hy⟩
  refine ⟨⟨hx.symm ▸ valid_scale ha hu, hy.symm ▸ valid_scale hb hv⟩, ?_⟩
  rw [hx,hy,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc p.1ᵀ,hi,zero_mul,mul_zero]

theorem rank_scale (X : Mat K m n) {u : Fin n → K} (hu : ∀ j, u j ≠ 0) :
    (X * diagonal u).rank = X.rank := by
  apply rank_mul_eq_left_of_det_ne_zero
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => hu j

theorem w_saturated : Saturated (W K r) := by
  intro p q hp h
  refine ⟨incident_saturated hp.1 h, ?_⟩
  obtain ⟨u,v,hu,hv,hx,hy⟩ := h
  rw [hx,hy,rank_scale _ hu,rank_scale _ hv]
  exact hp.2

theorem incident_closed : Closed coord {p : Point K | Valid p} (Incident K) := by
  refine ⟨fun _ h => h.1, fun p hp hn => ?_⟩
  have ex : ∃ i j, (p.1ᵀ * p.2) i j ≠ 0 := by
    by_contra! h
    exact hn ⟨hp, Matrix.ext h⟩
  obtain ⟨i,j,he⟩ := ex
  exact ⟨_, (poly_left.transpose.mul poly_right) i j,
    fun y hy => by change (y.1ᵀ * y.2) i j = 0; rw [hy.2]; rfl, he⟩

theorem separate_rank {F : Point K → Cols K} (hF : PolyMat coord F) {p : Point K}
    (hp : r < (F p).rank) : ∃ f, Poly coord f ∧
      (∀ y, (F y).rank ≤ r → f y = 0) ∧ f p ≠ 0 := by
  have hn := (rank_lt_iff_det (F p) (r+1)).not.mp (Nat.not_lt.mpr hp)
  push Not at hn
  obtain ⟨U,V,h⟩ := hn
  exact ⟨_, (((PolyMat.const U).mul hF).mul (.const V)).det, fun y hy =>
    (rank_lt_iff_det (F y) (r+1)).mp (Nat.lt_succ_of_le hy) U V, h⟩

theorem w_closed : Closed coord (Incident K) (W K r) := by
  refine ⟨fun _ h => h.1, fun p hp hn => ?_⟩
  by_cases hx : p.1.rank ≤ r
  · have hy : 9-r < p.2.rank := lt_of_not_ge fun h => hn ⟨hp,hx,h⟩
    obtain ⟨f,hf,he,hn⟩ := separate_rank (p := p) poly_right hy
    exact ⟨f,hf,fun y h => he y h.2.2,hn⟩
  · obtain ⟨f,hf,he,hn⟩ := separate_rank (p := p) poly_left (lt_of_not_ge hx)
    exact ⟨f,hf,fun y h => he y h.2.1,hn⟩

/-- Clearing denominators in the projection onto the kernel of Pᵀ.
The split takes U independently of Pᵀ, important over an isotropic field. -/
def complement (P : Mat K 9 r) (U : Mat K r 9) :=
  (U * P).det • (1 : Mat K 9 9) - P * (U * P).adjugate * U

theorem complement_vanish (P : Mat K 9 r) (U : Mat K r 9) :
    complement P U * P = 0 := by
  rw [complement, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

def release (P : Mat K 9 r) (U : Mat K r 9) (C : Mat K r 10) (Y : Cols K) :
    Point K := (P * C, (complement P U)ᵀ * Y)

theorem release_of_split {P : Mat K 9 r} {U : Mat K r 9} {C : Mat K r 10} {p : Point K}
    (hs : U * P = 1) (hx : P * C = p.1) (hy : Pᵀ * p.2 = 0) : release P U C p.2 = p := by
  refine Prod.ext hx ?_
  change (complement P U)ᵀ * p.2 = p.2
  rw [complement,hs,det_one,one_smul,adjugate_one,Matrix.mul_one,transpose_sub,transpose_one,
    transpose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hy,Matrix.mul_zero,sub_zero]

theorem release_mem {P : Mat K 9 r} {U : Mat K r 9} {C : Mat K r 10} {Y : Cols K}
    (hd : (U * P).det ≠ 0) (hv : Valid (release P U C Y)) :
    release P U C Y ∈ W K r := by
  have hop : Pᵀ * ((complement P U)ᵀ * Y) = 0 := by
    rw [← Matrix.mul_assoc, ← transpose_mul, complement_vanish, transpose_zero,Matrix.zero_mul]
  refine ⟨⟨hv,?_⟩, (rank_mul_le_left P C).trans (rank_le_width P), ?_⟩
  · change (P * C)ᵀ * ((complement P U)ᵀ * Y) = 0
    rw [transpose_mul,Matrix.mul_assoc,hop,Matrix.mul_zero]
  · have hs := rank_add_rank_le_card_of_mul_eq_zero hop
    rw [rank_transpose,Fintype.card_fin] at hs
    have hp := rank_mul_le_right U P
    rw [rank_of_det_ne_zero hd,Fintype.card_fin] at hp
    change ((complement P U)ᵀ * Y).rank ≤ 9-r
    omega

def join (X Y : Mat K m n) (t : K) := (1-t) • X + t • Y

theorem poly_join (X Y : Mat K m n) : PolyMat scalar (join X Y) := by
  intro i j
  have ht : Poly (scalar (K := K)) (fun t => t) := .axis ()
  exact ((Poly.const 1 |>.sub ht).mul (.const (X i j))).add (ht.mul (.const (Y i j)))

theorem good_columns {X : K → Cols K} (hp : PolyMat scalar X)
    (hx : ∀ j, (X 0).col j ≠ 0) : ∀ᶠ t in cofinite, ∀ j, (X t).col j ≠ 0 := by
  apply eventually_all.mpr
  intro j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx j)
  exact ((hp i j).nonzero (t := 0) hi).mono fun t h h0 => h (congrFun h0 i)

theorem w_irred [Infinite K] (hr : r ≤ 9) (h : (W K r).Nonempty) :
    Irred coord (W K r) := by
  apply irred_by_curves h
  intro x hx y hy
  obtain ⟨P,U,C,hs,hX,hY⟩ := split_of_mem hx hr
  obtain ⟨P',U',C',hs',hX',hY'⟩ := split_of_mem hy hr
  let γ := fun t => release (join P P' t) (join U U' t) (join C C' t) (join x.2 y.2 t)
  have h0 : γ 0 = x := by simpa [γ,join] using release_of_split hs hX hY
  have h1 : γ 1 = y := by simpa [γ,join] using release_of_split hs' hX' hY'
  have pp := poly_join P P'
  have pu := poly_join U U'
  have pq := pu.mul pp
  have pl : PolyMat scalar (fun t => (γ t).1) := pp.mul (poly_join C C')
  have pr : PolyMat scalar (fun t => (γ t).2) :=
    (((PolyMat.const 1).smul pq.det).sub ((pp.mul pq.adj).mul pu)).transpose.mul
      (poly_join x.2 y.2)
  refine ⟨γ,h0,h1,?_,?_⟩
  · rintro ⟨b,i,j⟩
    cases b
    · exact pl i j
    · exact pr i j
  · have hd := pq.det.nonzero (t := 0) (by simp [join,hs])
    have a := good_columns pl (h0.symm ▸ hx.1.1.1)
    have b := good_columns pr (h0.symm ▸ hx.1.1.2)
    exact (hd.and (a.and b)).mono fun t ht => release_mem ht.1 ht.2

end Biclique.Variety
