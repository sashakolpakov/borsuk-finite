import PointCount.Occurrences
import PointCount.BicliqueLoss

/-!
Assemble the point-basis count and sampling argument in Sections 1 and 9.
The input is the family of distinct vertices, the two families of forbidden
supports, and the events indexed by records. No probability space, asymptotic
notation or arithmetic on expanded decimal powers is needed.
-/

namespace PointCount
open BooleanCount Selection

variable {α : Type} [DecidableEq α]

/-- Every sample containing a forbidden independent set triggers a record.
The geometric and graph estimates needed to construct these events are inputs. -/
def Covered (u : List α) (m : Nat) (fs : List (List α)) (records : List (List α → Bool)) : Prop :=
  ∀ s ∈ layer u m, ∀ a ∈ fs, a ⊆ s → ∃ e ∈ records, e s = true

private theorem cover_both {u : List α} {m : Nat} {fs : List (List α)}
    {records : List (List α → Bool)} (cover : Covered u m fs records) (gs : List (List α)) :
    ∀ s ∈ layer u m, avoids (fs ++ gs) s = false →
      ∃ e ∈ records ++ gs.map hit, e s = true := by
  intro s hs bad
  apply Classical.byContradiction
  intro missed
  have ok : avoids (fs ++ gs) s = true := by
    rw [avoids_iff]
    intro a ha sub
    rcases List.mem_append.mp ha with f | g
    · obtain ⟨e, he, eok⟩ := cover s hs a f sub
      exact missed ⟨e, List.mem_append.mpr (.inl he), eok⟩
    · exact missed ⟨hit a, List.mem_append.mpr (.inr (List.mem_map_of_mem g)),
        decide_eq_true sub⟩
  exact Bool.noConfusion (ok.symm.trans bad)

private theorem monotone_decimal {a b : Nat} (h : a ≤ b) :
    pow10 a ≤ pow10 b := Nat.pow_le_pow_right (by decide) h

private theorem sample_le {n m : Nat} (hn : pow10 35500000 ≤ n)
    (hm : m ≤ pow10 16000000) : m ≤ n :=
  Nat.le_trans hm (Nat.le_trans (monotone_decimal
    (show 16000000 ≤ 35500000 by decide)) hn)

/-- Each support in gs is the ambient-order list of the twenty vertices of
a labeled copy. The full-ball estimate enters only through the length of gs.
The remaining quantitative input is the sum of the record-event counts. -/
theorem ordered_bounds {u : List α} (hu : u.Nodup) {m : Nat}
    (fs gs : List (List α)) (records : List (List α → Bool))
    (hn : pow10 35500000 ≤ u.length)
    (hm : m ≤ pow10 16000000)
    (supports : ∀ a ∈ gs, a.Sublist u ∧ a.length = 20)
    (upper : gs.length ≤ pow10 400 * (pow10 4000000)^90)
    (cover : Covered u m fs records)
    (record_loss : pow10 2000 * mass records (layer u m) ≤ (layer u m).length) :
    (pow10 1000 - 1) * falling u.length m <
      pow10 1000 * (ordered u m (fs ++ gs)).length ∧
    (ordered u m (fs ++ gs)).length ≤ falling u.length m := by
  have le := sample_le hn hm
  have positive : 0 < (layer u m).length := by rw [layer_length]; exact choose_pos le
  have copy_loss := BicliqueLoss.loss hn hm upper (occurrences hu le gs supports)
  have bounds := Selection.ordered_count (layer u m) records (gs.map hit) (avoids (fs ++ gs))
    positive (cover_both cover gs) record_loss copy_loss (fact m) (fact_pos m)
  rw [ordered_length, ← factorial_choose, ← layer_length]
  exact bounds

end PointCount
