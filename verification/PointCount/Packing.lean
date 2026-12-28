import PointCount.Density
import PointCount.Scales

/-!
Packing the local ordered counts in the selection argument.
The covering and local Fourier estimates supply one list of rectangles
for a scale with sufficiently many good centers. Right sides may overlap.
All inequalities on counts use natural numbers with denominators cleared.
-/

namespace PointCount

open Selection Records

variable {α : Type} {edge : α → α → Bool} {C : List α} {N D R a J i : Nat}

/-- Ordered pairs from L to T, including only those passing the given test. -/
def rectangle (edge : α → α → Bool) (L T : List α) : Nat :=
  (L.map fun x => (T.filter (edge x)).length).sum

/-- Here D = 1/ρ, R is the prefix modulus and a is the reciprocal radius.
The last inequality uses ρ_R = 1/(D R^7). -/
def Packed (edge : α → α → Bool) (C : List α) (N D R a : Nat) : Prop :=
  ∃ blocks : List (List α × List α),
    (∀ b ∈ blocks, b.1.Sublist C ∧ b.2.Sublist C) ∧
    blocks.Pairwise (fun b c => ∀ x ∈ b.1, x ∉ c.1) ∧
    R^7 * a^9 ≤ pow10 12 * blocks.length ∧
    ∀ b ∈ blocks, N^16 ≤ pow10 18 * D^2 * R^12 * a^17 * rectangle edge b.1 b.2

private theorem right_le (edge : α → α → Bool) (L : List α) {T : List α}
    (sub : T.Sublist C) : rectangle edge L T ≤ rectangle edge L C := by
  unfold rectangle
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (sub.filter _).length_le ih

private theorem left_le (edge : α → α → Bool) (hc : C.Nodup) {L : List α}
    (hl : L.Nodup) (sub : L ⊆ C) : rectangle edge L C ≤ orderedPairs edge C := by
  classical
  have sum_le {l r : List Nat} (s : l.Sublist r) : l.sum ≤ r.sum := by
    induction s with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih =>
      rw [List.sum_cons]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | cons_cons _ _ ih =>
      rw [List.sum_cons, List.sum_cons]
      exact Nat.add_le_add_left ih _
  let f := fun x => (C.filter (edge x)).length
  have p := BooleanCount.canonical_perm hc hl sub
  have canon : (BooleanCount.canonical C L).Sublist C := List.filter_sublist
  exact Nat.le_trans (Nat.le_of_eq (p.map f).sum_nat.symm) (sum_le (canon.map f))

/-- Summing local lower bounds only uses disjointness in the first coordinate. -/
theorem pack_rectangles (hc : C.Nodup) (blocks : List (List α × List α))
    (sub : ∀ b ∈ blocks, b.1.Sublist C ∧ b.2.Sublist C)
    (disjoint : blocks.Pairwise (fun b c => ∀ x ∈ b.1, x ∉ c.1))
    {B K : Nat} (lower : ∀ b ∈ blocks, B ≤ K * rectangle edge b.1 b.2) :
    blocks.length * B ≤ K * orderedPairs edge C := by
  have nd : (blocks.flatMap Prod.fst).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b hb => (sub b hb).1.nodup hc, ?_⟩
    apply disjoint.imp
    intro _ _ h x hx y hy eq
    subst y
    exact h x hx hy
  have inc : blocks.flatMap Prod.fst ⊆ C := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact (sub b hb).1.subset hx
  apply Nat.le_trans _ (Nat.mul_le_mul_left K (left_le edge hc nd inc))
  clear nd inc disjoint
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have tail := ih (fun z hz => sub z (List.mem_cons_of_mem _ hz))
      (fun z hz => lower z (List.mem_cons_of_mem _ hz))
    have first := Nat.le_trans (lower b (by simp))
      (Nat.mul_le_mul_left K (right_le edge b.1 (sub b (by simp)).2))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.flatMap_cons]
    unfold rectangle at *
    rw [List.map_append, List.sum_append, Nat.mul_add]
    exact Nat.add_le_add first tail

/-- Combining the two scale factors actually gives 10^30 in place of 10^31. -/
theorem packed_count (hc : C.Nodup) (hr : 0 < R) (ha : 0 < a)
    (data : Packed edge C N D R a) :
    N^16 ≤ pow10 30 * D^2 * R^5 * a^8 * orderedPairs edge C := by
  obtain ⟨blocks,sub,disjoint,many,lower⟩ := data
  have sum := pack_rectangles hc blocks sub disjoint lower
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos hr (n := 7))
    (Nat.pow_pos ha (n := 9)))
  apply Nat.le_trans (Nat.mul_le_mul_right (N^16) many)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left (pow10 12) sum)
  rw [show pow10 30 = pow10 12 * pow10 18 from Nat.pow_add 10 12 18,
    show R^12 = R^7 * R^5 from Nat.pow_add R 7 5,
    show a^17 = a^9 * a^8 from Nat.pow_add a 9 8]
  exact Nat.le_of_eq (by ac_rfl)

theorem packed_edge (hc : C.Nodup) (pos : 0 < J) (bound : J ≤ pow10 4730)
    (hi : i < 16) (localCounts : Packed edge C N D (J^i) (Scales.invS i)) :
    EdgeEstimate N D (orderedPairs edge C) := by
  obtain ⟨_,hr,ha,_⟩ := Scales.scale_bounds bound hi
  refine ⟨_, _, hr, ha, Nat.le_trans
    (packed_count hc (Nat.pow_pos pos) (Scales.invS_pos i) localCounts) ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (power_le (by decide)))))

open Lean.Grind Std

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- Inputs from the truncation, geometric covering and analytic counting steps.
The choice of scale and sum of the truncation errors are derived below. -/
def LocalData (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (edge : α → α → Bool) (C : List α) (N D J : Nat) : Prop :=
  ∃ (F G e : Nat → K) (cap : K), cap ≤ 1 ∧ 2 * (128 * (1-cap))^2 = 177^2 ∧
    F 0 ≤ Truncation.c 0 * (1 + 35 / 3000) ∧
    1 / 45 - 2 / 10000000 ≤ F 16 ∧
    (∀ i < 16, F (i+1) ≤ F i + (Truncation.c (i+1) - Truncation.c i) * G i + e i) ∧
    (∀ i < 16, e i ≤ Truncation.c (i+1) *
      ((3500 / 3) * Scales.r i + (19 / 10000) * Scales.d i)) ∧
    ∀ i < 16, cap + 2 / 10000000 < G i → Packed edge C N D (J^i) (Scales.invS i)

theorem LocalData.packed (data : LocalData K edge C N D J) :
    ∃ i < 16, Packed edge C N D (J^i) (Scales.invS i) := by
  obtain ⟨F,G,e,cap,le,eqn,initial,final,step,err,counts⟩ := data
  obtain ⟨i,hi,many⟩ := Truncation.good_scale F G e cap le eqn initial final step
    (Scales.error_sum e err)
  exact ⟨i, hi, counts i hi many⟩

theorem packed_scale_edge (hc : C.Nodup) (pos : 0 < J) (bound : J ≤ pow10 4730)
    (data : LocalData K edge C N D J) : EdgeEstimate N D (orderedPairs edge C) := by
  obtain ⟨i,hi,counts⟩ := data.packed
  exact packed_edge hc pos bound hi counts

end PointCount
