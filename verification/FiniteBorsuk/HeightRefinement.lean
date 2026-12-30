import FiniteBorsuk.HeightTerminal

/-!
Refining a prefix by one digit and a spatial cube by one scale.
These identities allow the recursively averaged table to be read
directly from the same finite set of vectors at any intermediate level.
-/
noncomputable section
open PointCount Configuration Prefix SieveData Set MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

theorem parent_integral {i : ℕ} (u : Index) {f g : Space → ℝ}
    (hf : IntegrableOn f (sideBox i u)) (hg : IntegrableOn g (sideBox i u))
    (eq : ∀ v, (∫ x in sideBox (i+1) v, f x) = ∫ x in sideBox (i+1) v, g x) :
    (∫ x in sideBox i u, f x) = ∫ x in sideBox i u, g x := by
  let I := {v : Index // sideBox (i+1) v ⊆ sideBox i u}
  let family := fun v : I => sideBox (i+1) v.val
  have cover : sideBox i u = ⋃ v, family v := by
    apply le_antisymm
    · intro x hx
      have sub : sideBox (i+1) (addr (i+1) x) ⊆ sideBox i u := by
        rw [← addr_iff.mp hx]
        exact fun _ hy => next_box hy
      exact mem_iUnion.mpr ⟨⟨_,sub⟩,addr_iff.mpr rfl⟩
    · exact iUnion_subset fun v => v.prop
  have meas : ∀ v, MeasurableSet (family v) := fun _ => side_measurable _ _
  have dis : Pairwise (Function.onFun Disjoint family) :=
    fun _ _ h => box_disjoint (Scales.invR_pos _) (fun e => h (Subtype.ext e))
  rw [cover] at hf hg ⊢
  rw [integral_iUnion meas dis hf,integral_iUnion meas dis hg]
  exact tsum_congr fun _ => eq _

theorem prefix_unique {i : ℕ} (hi : i ≤ 16) {x : Vector9} {a b : Tags (J^i)}
    (ha : inClass i x a) (hb : inClass i x b) : a = b :=
  digits_inj (InPrefix.unique Paper.prefix_collision (Paper.scale_dvd_half hi) ha hb)

theorem parent_prefix {i : ℕ} {t : Tags (J^i)} {v : Tags J} {x : Vector9}
    (hx : inClass (i+1) x (extend J i (t,v))) : inClass i x t := by
  obtain ⟨a,hb,hx⟩ := hx
  refine ⟨a,?_,hx⟩
  have d : J^i ∣ J^(i+1) := by rw [pow_succ]; exact dvd_mul_right _ _
  apply (hb.down (Int.natCast_dvd_natCast.mpr d)).trans
  intro k
  unfold digits
  rw [extend_val,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul]
  exact dvd_mul_right _ _

theorem child_tag {i : ℕ} (hi : i < 16) {x : Vector9} (hx : x ∈ Paper.A) :
    ∃ v, tagOf (i+1) x = extend J i (tagOf i x,v) := by
  obtain ⟨⟨t,v⟩,he⟩ := (extend J i).surjective (tagOf (i+1) x)
  have hm := tag_spec (i := i+1) hi hx
  rw [← he] at hm
  have ht := prefix_unique hi.le (parent_prefix hm) (tag_spec hi.le hx)
  subst t
  exact ⟨v,he.symm⟩

theorem child_hit {i : ℕ} (hi : i < 16) {x : Vector9} (hx : x ∈ Paper.A)
    (t : Tags (J^i)) (w : ℝ) :
    (∑ v : Tags J, if tagOf (i+1) x = extend J i (t,v) then w else 0) =
      if tagOf i x = t then w else 0 := by
  obtain ⟨u,he⟩ := child_tag hi hx
  simp only [he,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases h : tagOf i x = t <;> simp [h]

end FiniteBorsuk.Height
