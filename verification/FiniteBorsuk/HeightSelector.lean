import FiniteBorsuk.HeightSelectorCopies

/-!
# Deterministic selection on the published sieve

Use the lexicographic order of Sieve.universe. Give an event to every
candidate record within the proved budget and to every ordered labeling
of every perpendicular 10-by-10 copy. The input to the final theorem is
the same induced edge inequality used for the ordered count. The actual
list is specified without inspecting the population of full samples.
-/

namespace FiniteBorsuk.HeightSelector
open PointCount Configuration BooleanCount Selection Records Amplification

variable {α : Type} [DecidableEq α]

def specifications (u : List α) (v : α → Vector9) (m r : Nat) : List (Spec α) :=
  ((List.range (r+1)).flatMap (layer u)).map
    (fun F => ⟨F, residual (orth v) (cutoff u.length) u F, (m+44)/45⟩) ++
    (copies u v).map copy

theorem tests (u : List α) (v : α → Vector9) (m r : Nat) :
    (specifications u v m r).map Spec.test =
      events (orth v) (cutoff u.length) ((m+44)/45) r u ++ (copies u v).map hit := by
  simp only [specifications,List.map_append,List.map_map,Function.comp_def,test_copy]
  rfl

private theorem covered_both {u : List α} {m : Nat} (v : α → Vector9)
    {E : List (List α → Bool)} (cover : Covered u m (independentSets u v m) E) :
    ∀ s ∈ layer u m, avoids (independentSets u v m ++ bicliques u v) s = false →
      ∃ e ∈ E ++ (copies u v).map hit, e s = true := by
  intro s hs bad
  apply Classical.byContradiction
  intro missed
  have ok : avoids (independentSets u v m ++ bicliques u v) s = true := by
    rw [avoids_iff]
    intro a ha sub
    rcases List.mem_append.mp ha with f | g
    · obtain ⟨e,he,hit'⟩ := cover s hs a f sub
      exact missed ⟨e,List.mem_append.mpr (.inl he),hit'⟩
    · exact missed ⟨hit a,List.mem_append.mpr (.inr
        (List.mem_map_of_mem ((copies_iff v).mpr g))),decide_eq_true sub⟩
  exact Bool.noConfusion (ok.symm.trans bad)

theorem select_sample {u : List α} (hu : u.Nodup) (v : α → Vector9) {m r : Nat}
    (hm : m = 10^40 * r) (hr : 0 < r) (large : r*r ≤ u.length)
    (hmn : m ≤ u.length) (hn : pow10 35500000 ≤ u.length)
    (hi : u.length < pow10 36000000) (hm' : m ≤ pow10 16000000)
    (upper : (copies u v).length ≤ pow10 400 * (pow10 4000000)^90)
    (dense : ∀ C : List α, C.Sublist u → cutoff u.length ≤ C.length →
      u.length * u.length ≤ r * orderedPairs (orth v) C) :
    run u m (specifications u v m r) ∈ tuples u v m := by
  have pos : 0 < u.length := Nat.lt_of_lt_of_le (power_pos _) hn
  have pivots : MaxDegree (orth v) u (cutoff u.length) (u.length / r) :=
    maxDegree_of_pairs (orth v) (cutoff_pos pos)
      (fun C sub size => pivot_degree hr (dense C sub size))
  have recCover := covered (m := m) hu v pivots (division_budget hr large)
  have posLayer : 0 < (layer u m).length := by rw [layer_length]; exact choose_pos hmn
  have copyLoss := BicliqueLoss.loss hn hm' upper
    (occurrences (k := 20) hu hmn (copies u v) (fun _ h => copies_support h))
  obtain ⟨s,hs,chosen,ok⟩ := select_valid _ _ _ _ _ posLayer (separates hu m)
    (covered_both v recCover) (record_loss hu _ pos hi hr hm hmn) copyLoss
  rw [run_eq hu (s := s) (by rw [tests]; exact chosen)]
  obtain ⟨sub,len⟩ := mem_layer.mp hs
  rw [tuples,ordered,List.mem_flatMap]
  exact ⟨s,mem_valid.mpr ⟨sub,len,ok⟩,(mem_orders len).mpr (List.Perm.refl s)⟩

attribute [local instance] Sieve.vectorEq
open Shift

theorem height_run {M : Nat} {w : Int} {u v : Vector9} (chart : Chart M u v w)
    (small : M ≤ pow10 160000) (big : 10^10 < M^2)
    (edge : HeightEdges M (pow10 4000000) u v) :
    let U := Sieve.universe M (pow10 4000000) u v
    run U (pow10 16000000) (specifications U id (pow10 16000000) (pow10 15999960)) ∈
      tuples U id (pow10 16000000) := by
  obtain ⟨lo,hi,size⟩ := height_bounds chart small big
  let U := Sieve.universe M (pow10 4000000) u v
  have nd := Sieve.universe_nodup M (pow10 4000000) u v
  have sq : pow10 15999960 * pow10 15999960 ≤ U.length :=
    Nat.le_trans (Nat.le_of_eq (record_square _)) (Nat.le_trans (power_le (by decide)) (Nat.le_of_lt lo))
  have positive : 0 < M := by have := chart.positive; omega
  have up := labeled_bound (n := 4000000) (by decide) nd id (fun _ _ _ _ eq => eq)
    (Sieve.universe_coord_bounds _ _ _ _)
  exact select_sample nd id (sample_size 15999960) (power_pos _) sq
    (Nat.le_trans (power_le (by decide)) (Nat.le_of_lt lo)) (Nat.le_of_lt lo) hi (Nat.le_refl _) up
    (fun C hc large => edge_budget (Nat.mul_pos (by decide) (Nat.pow_pos positive))
      size (edge C hc large))

open SieveData

/-- One completely specified list in ambient order. -/
def chosen : List Vector9 :=
  run Paper.A (pow10 16000000) (specifications Paper.A id (pow10 16000000) (pow10 15999960))

/-- The sieve size and the copy bound are discharged by the arithmetic data. -/
theorem chosen_mem (edge : HeightEdges M (pow10 4000000) u v) :
    chosen ∈ Paper.samples :=
  height_run chart Paper.modulus_bound Paper.modulus_large edge

end FiniteBorsuk.HeightSelector
