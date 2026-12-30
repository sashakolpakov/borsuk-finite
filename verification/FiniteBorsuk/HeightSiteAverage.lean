import FiniteBorsuk.HeightSiteCount
import FiniteBorsuk.HeightPatch

/-!
The mean occupancy over a permitted child class is its empirical
density wherever the real patch meets the smaller ball. The definition
also works on the grids with extra coprime moduli.
-/
noncomputable section
open PointCount SieveData Configuration Prefix Set MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def siteField (S : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) (z : Space) : ℝ :=
  (∑ a ∈ sites L i t, occupancy S L a z) / (sites L i t).card

variable {i L : ℕ} {t : Tags (J^i)} {S : Finset Vector9}

theorem site_measurable (S : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) :
    Measurable (siteField S L i t) :=
  (Finset.measurable_fun_sum (sites L i t) (fun a _ =>
    field_measurable (residuePart S L a) L N₄₄ 1)).div_const _

theorem occupancy_range (hL : 0 < L) (S : Finset Vector9) (a : Vector9) (z : Space) :
    occupancy S L a z ∈ Icc (0:ℝ) 1 := by
  rw [occupancy_exact hL]
  split <;> simp

theorem site_range (hL : 0 < L) (S : Finset Vector9) (i : ℕ) (t : Tags (J^i)) (z : Space) :
    siteField S L i t z ∈ Icc (0:ℝ) 1 := by
  have h := fun a => occupancy_range hL S a z
  refine ⟨div_nonneg (Finset.sum_nonneg (fun a _ => (h a).1)) (Nat.cast_nonneg _),?_⟩
  unfold siteField
  by_cases pos : (sites L i t).card = 0
  · rw [pos,Nat.cast_zero,div_zero]
    exact zero_le_one
  rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero pos))]
  exact (Finset.sum_le_sum (s := sites L i t) (fun a _ => (h a).2)).trans_eq (by simp)

theorem site_card (hi : i ≤ 16) (t : Tags (J^i)) :
    (sites M i t).card = (Paper.halfM/J^i)^7 := by
  have h := Paper.prefix_count hi 0 (digits t)
  unfold Prefix.count at h
  rw [← h,← List.toFinset_card_of_nodup (select_nodup (box_nodup _ _) _)]
  apply congrArg Finset.card
  ext a
  rw [sites,HeightArc.mem_permitted,List.mem_toFinset,mem_select,Prefix.mem_box]

theorem wrapped_mem (v : Vector9) :
    wrap 0 M v ∈ sites M i t ↔ inClass i v t := by
  rw [sites,HeightArc.mem_permitted,and_iff_right (wrap_inside Paper.prefix_modulus_pos _ _)]
  exact (InPrefix.periodic (wrap_cong _ _ _)).symm

theorem site_representation (hi : i ≤ 16) (S : Finset Vector9) (t : Tags (J^i)) :
    siteField S M i t = field (S.filter (fun v => inClass i v t)) M N₄₄
      ((Paper.halfM/J^i)^7) := by
  funext z
  rw [siteField,site_card hi,field_sum]
  simp only [occupancy,field_sum,Nat.cast_one,div_one,residuePart]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have e : S.filter (fun v => wrap 0 M v ∈ sites M i t) = S.filter (fun v => inClass i v t) := by
    ext v
    rw [Finset.mem_filter,Finset.mem_filter,wrapped_mem]
  rw [e]

variable {C : List Vector9} {x z : Space}

theorem empirical_site (sub : C.Sublist Paper.A) (hi : i < 16) (u : Tags J)
    (hz : z ∈ finePatch i x) :
    siteField (nearby C i t x).toFinset M (i+1) (extend J i (t,u)) z =
      (trimmedSet sub).observed (i+1) (extend J i (t,u)) z := by
  rw [site_representation (i := i+1) hi,TrimmedSet.observed,field,field]
  suffices h : hits ((nearby C i t x).toFinset.filter
        (fun v => inClass (i+1) v (extend J i (t,u)))) M N₄₄ z =
      hits ((trimmedSet sub).portion (i+1) (extend J i (t,u))) M N₄₄ z by rw [h]
  ext a
  simp only [hits,Finset.mem_filter]
  constructor
  · rintro ⟨ha,hc⟩
    obtain ⟨hmem,he⟩ := ha
    obtain ⟨hC,ht,_⟩ := mem_nearby.mp (List.mem_toFinset.mp hmem)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hC,ht⟩,
      prefix_unique (i := i+1) hi (tag_spec hi (sub.subset hC)) he⟩,hc⟩
  rintro ⟨ha,hc⟩
  have e := (Finset.mem_filter.mp ha).2
  have ht := tag_spec (i := i+1) hi ((trimmedSet sub).subset _ (Finset.mem_filter.mp ha).1)
  rw [e] at ht
  exact ⟨⟨List.mem_toFinset.mpr (hit_in_list sub hi hz ha hc),ht⟩,hc⟩

end FiniteBorsuk.Height
