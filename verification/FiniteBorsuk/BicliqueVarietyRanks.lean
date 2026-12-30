module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Linear algebra for the incidence variety in the bipartite count. All matrices
are over the ground field, including when it is not formally real. No positivity
or direct sum of a subspace and its orthogonal is used. -/

@[expose] public noncomputable section

open Matrix Submodule Module
open scoped Classical

namespace Biclique.Variety

variable {K : Type*} [Field K] {m n r d : ℕ}

abbrev Mat (K : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) K
abbrev Cols (K : Type*) := Mat K 9 10
abbrev Point (K : Type*) := Cols K × Cols K

/-- Representatives of the points of the product of twenty projective spaces. -/
def Valid (p : Point K) : Prop := (∀ j, p.1.col j ≠ 0) ∧ ∀ j, p.2.col j ≠ 0

def Incident (K : Type*) [Field K] : Set (Point K) := {p | Valid p ∧ p.1ᵀ * p.2 = 0}

def W (K : Type*) [Field K] (r : ℕ) : Set (Point K) :=
  {p | p ∈ Incident K ∧ p.1.rank ≤ r ∧ p.2.rank ≤ 9-r}

theorem intermediate_plane {S T : Submodule K (Fin m → K)} (hst : S ≤ T)
    (hs : finrank K S ≤ r) (ht : r ≤ finrank K T) :
    ∃ L : Submodule K (Fin m → K), S ≤ L ∧ L ≤ T ∧ finrank K L = r := by
  induction r, hs using Nat.le_induction with
  | base => exact ⟨S, le_rfl, hst, rfl⟩
  | succ k _ ih =>
    obtain ⟨L,hL,hLT,hd⟩ := ih (Nat.le_of_succ_le ht)
    have hn : ¬ T ≤ L := fun h => by have := Submodule.finrank_mono h; omega
    change ¬ ∀ x, x ∈ T → x ∈ L at hn
    push Not at hn
    obtain ⟨x,hx,hx'⟩ := hn
    exact ⟨L ⊔ K ∙ x, hL.trans le_sup_left, sup_le hLT (by rw [span_singleton_le_iff_mem]; exact hx),
      (finrank_sup_span_singleton hx').trans (congrArg Nat.succ hd)⟩

theorem split_plane (L : Submodule K (Fin m → K)) (h : finrank K L = r) :
    ∃ (P : Mat K m r) (U : Mat K r m), U * P = 1 ∧ P.mulVecLin.range = L := by
  let e : (Fin r → K) ≃ₗ[K] L := LinearEquiv.ofFinrankEq _ _ (by simp [h])
  let f := L.subtype.comp e.toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (L.subtype_injective.comp e.injective))
  refine ⟨toLin'.symm f, toLin'.symm g, ?_, ?_⟩
  · apply toLin'.injective
    rw [toLin'_mul, toLin'_one, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hg]
  · change LinearMap.range (toLin' (toLin'.symm f)) = L
    rw [LinearEquiv.apply_symm_apply]
    exact (LinearMap.range_comp_of_range_eq_top _ e.range).trans L.range_subtype

theorem factor_range {P : Mat K m r} {X : Mat K m n}
    (h : X.mulVecLin.range ≤ P.mulVecLin.range) : ∃ C : Mat K r n, P * C = X := by
  have aux (j : Fin n) : ∃ v, P.mulVecLin v = X.col j :=
    h (by rw [range_mulVecLin]; exact subset_span (Set.mem_range_self j))
  choose v hv using aux
  refine ⟨Matrix.of fun i j => v j i, ?_⟩
  ext i j
  exact congrFun (hv j) i

/-- Generalized minors. This criterion makes rank bounds polynomial conditions
without choosing independent row and column index sets. -/
theorem rank_lt_iff_det (X : Mat K m n) (k : ℕ) :
    X.rank < k ↔ ∀ (U : Mat K k m) (V : Mat K n k), (U * X * V).det = 0 := by
  constructor
  · intro h U V
    by_contra hn
    have he := rank_of_det_ne_zero hn
    rw [Fintype.card_fin] at he
    exact h.not_ge (he ▸ (rank_mul_le_left (U * X) V).trans (rank_mul_le_right U X))
  · intro h
    by_contra! hn
    obtain ⟨L,_,hl,hd⟩ := intermediate_plane (S := ⊥) (T := X.mulVecLin.range)
      bot_le (by simp) (show k ≤ finrank K X.mulVecLin.range from hn)
    obtain ⟨P,U,hU,hP⟩ := split_plane L hd
    obtain ⟨V,hV⟩ := factor_range (P := X) (X := P) (hP.le.trans hl)
    have he := h U V
    rw [Matrix.mul_assoc,hV,hU,det_one] at he
    exact one_ne_zero he

theorem range_ker {X : Mat K m n} {Y : Mat K m d} :
    X.mulVecLin.range ≤ Yᵀ.mulVecLin.ker ↔ Xᵀ * Y = 0 := by
  rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul]
  change toLin' (Yᵀ * X) = 0 ↔ _
  rw [map_eq_zero_iff _ toLin'.injective, ← transpose_eq_zero, transpose_mul,
    transpose_transpose]

theorem perp_dimension (Y : Mat K m n) :
    Y.rank + finrank K Yᵀ.mulVecLin.ker = m := by
  have h := Yᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, rank_transpose, finrank_pi, Fintype.card_fin] at h
  exact h

theorem plane_iff {p : Point K} (h : Valid p) (hr : r ≤ 9) :
    p ∈ W K r ↔ ∃ L : Submodule K (Fin 9 → K),
      p.1.mulVecLin.range ≤ L ∧ L ≤ p.2ᵀ.mulVecLin.ker ∧ finrank K L = r := by
  have he := perp_dimension p.2
  constructor
  · rintro ⟨⟨_,hi⟩,hx,hy⟩
    exact intermediate_plane (range_ker.mpr hi) hx (by omega)
  · rintro ⟨L,hx,hy,hd⟩
    have hL := Submodule.finrank_mono hy
    exact ⟨⟨h,range_ker.mp (hx.trans hy)⟩, (Submodule.finrank_mono hx).trans hd.le, by omega⟩

theorem split_of_mem {p : Point K} (h : p ∈ W K r) (hr : r ≤ 9) :
    ∃ (P : Mat K 9 r) (U : Mat K r 9) (C : Mat K r 10),
      U * P = 1 ∧ P * C = p.1 ∧ Pᵀ * p.2 = 0 := by
  obtain ⟨L,hx,hy,hd⟩ := (plane_iff h.1.1 hr).mp h
  obtain ⟨P,U,hU,hP⟩ := split_plane L hd
  obtain ⟨C,hC⟩ := factor_range (hx.trans hP.ge)
  exact ⟨P,U,C,hU,hC,range_ker.mp (hP.le.trans hy)⟩

theorem rank_pos {X : Mat K m n} {j : Fin n} (h : X.col j ≠ 0) : 0 < X.rank := by
  have hs : K ∙ X.col j ≤ X.mulVecLin.range := by
    rw [range_mulVecLin, span_singleton_le_iff_mem]
    exact subset_span (Set.mem_range_self j)
  have hl := Submodule.finrank_mono hs
  rw [finrank_span_singleton h] at hl
  exact hl

theorem rank_sum {p : Point K} (h : p ∈ Incident K) : p.1.rank + p.2.rank ≤ 9 := by
  simpa only [rank_transpose,Fintype.card_fin] using rank_add_rank_le_card_of_mul_eq_zero h.2

theorem incident_iff {p : Point K} : p ∈ Incident K ↔ ∃ r, 1 ≤ r ∧ r ≤ 8 ∧ p ∈ W K r := by
  constructor
  · intro h
    have hs := rank_sum h
    have h₂ := rank_pos (h.1.2 0)
    exact ⟨p.1.rank, rank_pos (h.1.1 0), by omega, h, le_rfl, by omega⟩
  · rintro ⟨r,_,_,h⟩
    exact h.1

theorem distinct_cols {X : Cols K} {i j : Fin 10}
    (hi : X.col i ≠ 0) (hd : ∀ c : K, X.col j ≠ c • X.col i) : 2 ≤ X.rank := by
  have hs : K ∙ X.col i ≤ X.mulVecLin.range := by
    rw [range_mulVecLin, span_singleton_le_iff_mem]
    exact subset_span (Set.mem_range_self i)
  have hj : X.col j ∈ X.mulVecLin.range := by
    rw [range_mulVecLin]
    exact subset_span (Set.mem_range_self j)
  have hn : X.col j ∉ K ∙ X.col i := by
    intro h
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h
    exact hd c hc.symm
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hs
    (fun e => hn (e.symm ▸ hj)))
  rw [finrank_span_singleton hi] at hl
  exact hl

/-- Distinctness within each row already rules out both end components. -/
theorem distinct_range {p : Point K} (h : p ∈ W K r)
    (hx : ∀ c : K, p.1.col 1 ≠ c • p.1.col 0)
    (hy : ∀ c : K, p.2.col 1 ≠ c • p.2.col 0) : 2 ≤ r ∧ r ≤ 7 := by
  have a := distinct_cols (h.1.1.1 0) hx
  have b := distinct_cols (h.1.1.2 0) hy
  have c := h.2.1
  have d := h.2.2
  omega

end Biclique.Variety
