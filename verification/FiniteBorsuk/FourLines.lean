import FiniteBorsuk.BicliqueCount

/-!
Section 1. The shorter bipartite test on the selected representatives.
The generators can be chosen among the selected lines themselves.
-/
open Module Submodule
open scoped RealInnerProductSpace
namespace Biclique

private theorem orth_span {a b : Finset E} (h : ∀ x ∈ a, ∀ y ∈ b, ⟪x,y⟫ = 0) :
    span ℝ (b : Set E) ≤ (span ℝ (a : Set E))ᗮ := by
  apply span_le.mpr
  intro y hy
  apply ((span ℝ (a : Set E)).mem_orthogonal y).mpr
  have sub : span ℝ (a : Set E) ≤ (ℝ ∙ y)ᗮ :=
    span_le.mpr fun x hx => mem_orthogonal_singleton_iff_inner_left.mpr (h x hx y hy)
  exact fun _ hx => mem_orthogonal_singleton_iff_inner_left.mp (sub hx)

def containsTen (s : Finset E) (P : Plane) :=
  ∃ a : Finset E, a ⊆ s ∧ a.card = 10 ∧ (a : Set E) ⊆ P

private theorem four_basis {a b s : Finset E} (ha : a ⊆ s) (hb : b ⊆ s)
    (ca : a.card = 10) (cb : b.card = 10)
    (h : ∀ x ∈ a, ∀ y ∈ b, ⟪x,y⟫ = 0) (small : finrank ℝ (span ℝ (a : Set E)) ≤ 4) :
    ∃ t : Finset E, t ⊆ s ∧ t.card ≤ 4 ∧
      containsTen s (span ℝ (t : Set E)) ∧ containsTen s (span ℝ (t : Set E))ᗮ := by
  obtain ⟨t,sub,card,eq,_⟩ := exists_finset_span_eq_linearIndepOn ℝ (a : Set E)
  refine ⟨t,fun _ hx => ha (sub hx),card.trans_le small,?_⟩
  rw [eq]
  exact ⟨⟨a,ha,ca,subset_span⟩,⟨b,hb,cb,span_le.mp (orth_span h)⟩⟩

theorem four_line_test (s : Finset E) (nz : 0 ∉ s) :
    (∃ a b : Finset E, a ⊆ s ∧ b ⊆ s ∧ a.card = 10 ∧ b.card = 10 ∧
      Disjoint a b ∧ ∀ x ∈ a, ∀ y ∈ b, ⟪x,y⟫ = 0) ↔
    ∃ t : Finset E, t ⊆ s ∧ t.card ≤ 4 ∧
      containsTen s (span ℝ (t : Set E)) ∧ containsTen s (span ℝ (t : Set E))ᗮ := by
  constructor
  · rintro ⟨a,b,ha,hb,ca,cb,_,h⟩
    have h1 := (span ℝ (a : Set E)).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := finrank_mono (orth_span h)
    by_cases small : finrank ℝ (span ℝ (a : Set E)) ≤ 4
    · exact four_basis ha hb ca cb h small
    · exact four_basis hb ha cb ca (fun y hy x hx => (real_inner_comm _ _).trans (h x hx y hy))
        (by omega)
  · rintro ⟨t,_,_,⟨a,ha,ca,hp⟩,⟨b,hb,cb,hq⟩⟩
    have h : ∀ x ∈ a, ∀ y ∈ b, ⟪x,y⟫ = 0 :=
      fun _ hx _ hy => (span ℝ (t : Set E)).inner_right_of_mem_orthogonal (hp hx) (hq hy)
    refine ⟨a,b,ha,hb,ca,cb,Finset.disjoint_left.mpr ?_,h⟩
    intro x hx hy
    exact nz ((inner_self_eq_zero.mp (h x hx x hy)) ▸ ha hx)

end Biclique
