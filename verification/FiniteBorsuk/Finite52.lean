import FiniteBorsuk.HurwitzCap
import FiniteBorsuk.HurwitzOrderFive

/-!
# Fifty-two parts in dimension forty-four

The compact quaternionic cap theorem discharges the geometric
hypothesis of the order-five lattice transfer. All conclusions below
are about finite sets in real Euclidean spaces.
-/

namespace FiniteBorsuk

/-- At least 52+k smaller-diameter pieces can be necessary in dimension 44+k. -/
theorem finite_borsuk_52 (k : ℕ) : Augment.Obstruction (44+k) (51+k) :=
  Hurwitz.quaternionic_order_five Hurwitz.Lattice.Frame.projective_cap k

/-- The dimension-44 statement using only standard metric and set notation. -/
theorem finite_dim_44_52 :
    ∃ S : Set (EuclideanSpace ℝ (Fin 44)), S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin 51 → Set (EuclideanSpace ℝ (Fin 44)), (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S :=
  finite_borsuk_52 0

/-- Every cover of this finite set by strictly smaller pieces has at
least d+8 indices. The pieces can overlap. -/
theorem finite_borsuk_plus_eight (d : ℕ) (hd : 44 ≤ d) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)), S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
      ∀ {ι : Type*} [Fintype ι] (P : ι → Set (EuclideanSpace ℝ (Fin d))),
        (⋃ i, P i) = S → (∀ i, Metric.diam (P i) < Metric.diam S) →
          d + 8 ≤ Fintype.card ι := by
  have ho : Augment.Obstruction d (d+7) := by
    convert finite_borsuk_52 (d-44) using 1 <;> omega
  obtain ⟨S,hfin,hdiam,hno⟩ := ho
  refine ⟨S,hfin,hdiam,?_⟩
  intro ι inst P hP hsmall
  by_contra! hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin (d+7)) by rw [Fintype.card_fin]; omega)
  let Q := Function.extend f P (fun _ => ∅)
  have he (i : ι) : Q (f i) = P i := f.injective.extend_apply _ _ _
  have hzero (j : Fin (d+7)) (hj : ¬ ∃ i, f i = j) : Q j = ∅ :=
    Function.extend_apply' _ _ _ hj
  apply hno
  refine ⟨Q, ?_, ?_⟩
  · rw [← hP]
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun j => ?_
      by_cases hj : ∃ i, f i = j
      · obtain ⟨i,rfl⟩ := hj
        rw [he]
        exact Set.subset_iUnion P i
      · rw [hzero j hj]
        exact Set.empty_subset _
    · exact Set.iUnion_subset fun i => (he i) ▸ Set.subset_iUnion Q (f i)
  · intro j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [he]; exact hsmall i
    · rw [hzero j hj,Metric.diam_empty,hdiam]
      positivity

end FiniteBorsuk
