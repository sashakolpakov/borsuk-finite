import PointCount.Weighted
import FiniteBorsuk.WeightedSlice

/-! Section 10. A seven-flat through the origin in a line's orthogonal
hyperplane is specified by one further unit normal. The weight maximum
exists because its incidence set on the sample takes finitely many values. -/

open Module Submodule
open scoped RealInnerProductSpace Classical

noncomputable section

namespace PointCount.Weighted.Geometry

abbrev Space := EuclideanSpace ℝ (Fin 9)

variable {α : Type} (X : α → Space)

def perp (i j : α) : Prop := ⟪X i, X j⟫ = 0

theorem perp_symm (i j : α) (h : perp X i j) : perp X j i :=
  inner_eq_zero_symm.mp h

def hyper (i : α) : Submodule ℝ Space := (ℝ ∙ X i)ᗮ

def generated : List α → Submodule ℝ Space
  | [] => ⊥
  | j :: s => generated s ⊔ ℝ ∙ X j

def valid (i : α) (s : List α) : Prop :=
  generated X s ≤ hyper X i ∧ finrank ℝ (generated X s) = s.length

def cut (i : α) (v : Space) (j : α) : Prop :=
  perp X i j ∧ ⟪v, X j⟫ = 0

def flat (i : α) (p : α → Prop) : Prop :=
  ∃ v : Space, ‖v‖ = 1 ∧ ⟪X i, v⟫ = 0 ∧ p = cut X i v

variable {X}

theorem hyper_dim {i : α} (hi : ‖X i‖ = 1) : finrank ℝ (hyper X i) = 8 := by
  have hx : X i ≠ 0 := norm_ne_zero_iff.mp (hi.symm ▸ one_ne_zero)
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton hx, finrank_euclideanSpace_fin]

/-- Extend a subspace of dimension less than eight to a flat in the
perpendicular hyperplane by choosing a normal in the remaining directions. -/
theorem find_normal {i : α} (hi : ‖X i‖ = 1) {S : Submodule ℝ Space}
    (hs : S ≤ hyper X i) (hd : finrank ℝ S < 8) :
    ∃ v : Space, ‖v‖ = 1 ∧ ⟪X i, v⟫ = 0 ∧ S ≤ (ℝ ∙ v)ᗮ := by
  let K := Sᗮ ⊓ hyper X i
  have hp : 0 < finrank ℝ K := by
    have h : finrank ℝ S + finrank ℝ K = 8 :=
      (Submodule.finrank_add_inf_finrank_orthogonal hs).trans (hyper_dim hi)
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  have hm : (u : Space) ∈ Sᗮ ⊓ hyper X i := u.property
  refine ⟨u, hu, mem_orthogonal_singleton_iff_inner_right.mp hm.2, ?_⟩
  intro y hy
  exact mem_orthogonal_singleton_iff_inner_right.mpr ((S.mem_orthogonal' u).mp hm.1 y hy)

theorem start_valid (i : α) : valid X i [] := by
  rw [valid, generated, List.length_nil]
  exact ⟨bot_le, Submodule.finrank_eq_zero.mpr rfl⟩

theorem extend_valid {i : α} (hi : ‖X i‖ = 1) {s : List α}
    (len : s.length < 8) (ok : valid X i s) :
    ∃ p, flat X i p ∧ ∀ j, perp X i j → ¬p j → valid X i (j :: s) := by
  obtain ⟨v,hv,ho,hs⟩ := find_normal hi ok.1 (ok.2.trans_lt len)
  refine ⟨cut X i v, ⟨v,hv,ho,rfl⟩, ?_⟩
  intro j he hn
  have out : X j ∉ generated X s := fun hj =>
    hn ⟨he, mem_orthogonal_singleton_iff_inner_right.mp (hs hj)⟩
  constructor
  · exact sup_le ok.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (mem_orthogonal_singleton_iff_inner_right.mpr he))
  · rw [generated, Submodule.finrank_sup_span_singleton out, ok.2, List.length_cons]

theorem unique_valid (hu : ∀ i, ‖X i‖ = 1)
    (distinct : Function.Injective (fun i => ℝ ∙ X i)) {i j : α} {s : List α}
    (len : s.length = 8) (h : valid X i s) (h' : valid X j s) : i = j := by
  have eq (k : α) (hk : valid X k s) : generated X s = hyper X k :=
    Submodule.eq_of_le_of_finrank_eq hk.1 ((hk.2.trans len).trans (hyper_dim (hu k)).symm)
  have eq' := congrArg Submodule.orthogonal ((eq i h).symm.trans (eq j h'))
  apply distinct
  simpa only [hyper, Submodule.orthogonal_orthogonal] using eq'

variable [Fintype α]

theorem maximizing_normal (u : List α) (w : α → ℝ) {i : α} (hi : ‖X i‖ = 1) :
    ∃ v, ‖v‖ = 1 ∧ ⟪X i, v⟫ = 0 ∧ ∀ p, flat X i p →
      mass u w (fun j => perp X i j ∧ p j) ≤
      mass u w (fun j => perp X i j ∧ cut X i v j) := by
  let candidates := Finset.univ.filter (flat X i)
  have nonempty : candidates.Nonempty := by
    obtain ⟨p,hp,_⟩ := extend_valid hi (s := []) (by simp) (start_valid i)
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image candidates
    (fun p => mass u w (fun j => perp X i j ∧ p j)) nonempty
  obtain ⟨v,hv,ho,rfl⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨v,hv,ho,fun q hq => hm q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)⟩

theorem flat_data (u : List α) (w : α → ℝ) (hu : ∀ i, ‖X i‖ = 1)
    (distinct : Function.Injective (fun i => ℝ ∙ X i)) :
    ∃ V : α → Space, (∀ i, ‖V i‖ = 1) ∧ (∀ i, ⟪X i, V i⟫ = 0) ∧
      FlatData u w (perp X) (fun i => cut X i (V i)) (valid X) (flat X) := by
  choose V hv ho hm using fun i => maximizing_normal u w (hu i)
  refine ⟨V,hv,ho,fun i _ => start_valid i, ?_, fun i _ => hm i, ?_⟩
  · intro s _ len i _ h
    obtain ⟨p,hp,ext⟩ := extend_valid (hu i) len h
    exact ⟨p,hp,fun j _ => ext j⟩
  · intro s _ len i _ j _ h h'
    exact unique_valid hu distinct len h h'

end PointCount.Weighted.Geometry
