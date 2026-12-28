import PointCount.Analysis
import PointCount.Cells

/-!
Selection of local rectangles by overlap of their first supports.
This works for an arbitrary space of centers, even an infinite one.
A finite subcover bound suffices. No enumeration of real centers and
no compactness principle enter the selection.
-/

namespace PointCount.Centers
open Selection Configuration Records Lean.Grind Std
attribute [local instance] Semiring.natCast
attribute [local instance] Sieve.vectorEq

variable {B : Type} {α : Type}

/-- When a left support is disjoint from all previous ones, prepend it.
If this is impossible then every support meets one already chosen. -/
theorem select (L : B → List α) (k c : Nat)
    (cover : ∀ s : List B, (∀ b, ∃ d ∈ s, ∃ x ∈ L b, x ∈ L d) → k ≤ c * s.length)
    (pos : 0 < c) :
    ∃ s : List B, s.Pairwise (fun b d => ∀ x ∈ L b, x ∉ L d) ∧ k ≤ c * s.length := by
  classical
  apply Classical.byContradiction
  intro none
  have build (l : Nat) : ∃ s : List B, s.length = l ∧
      s.Pairwise (fun b d => ∀ x ∈ L b, x ∉ L d) := by
    induction l with
    | zero => exact ⟨[], rfl, List.Pairwise.nil⟩
    | succ l ih =>
      obtain ⟨s, len, disj⟩ := ih
      have more : ∃ b, ∀ d ∈ s, ∀ x ∈ L b, x ∉ L d := by
        apply Classical.byContradiction
        intro h
        apply none
        refine ⟨s, disj, cover s ?_⟩
        intro b
        apply Classical.byContradiction
        intro miss
        exact h ⟨b, fun d hd x hx hxd => miss ⟨d,hd,x,hx,hxd⟩⟩
      obtain ⟨b,hb⟩ := more
      exact ⟨b :: s, by rw [List.length_cons, len], List.pairwise_cons.mpr ⟨hb,disj⟩⟩
  obtain ⟨s,len,disj⟩ := build k
  exact none ⟨s, disj, len.symm ▸ Nat.le_mul_of_pos_left k pos⟩

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
  [OrderedRing K]

/-- Volume in units of s⁹. The partnered centers have excess fraction
above 2·10⁻⁷ and the annulus has volume above three. Each covering ball
of radius 3s has volume at most 4·3⁹ in these units. -/
private theorem cover_size (k j : Nat) (volume : K)
    (lower : 3 * 2 / 10000000 * (k : K) ≤ volume)
    (upper : volume ≤ 4 * 3^9 * (j : K)) : k ≤ pow10 12 * j := by
  apply OrderedRing.le_of_natCast_le_natCast (R := K)
  rw [Semiring.natCast_mul, show pow10 12 = 1000000000000 by decide]
  have hj : 0 ≤ (j : K) := OrderedRing.natCast_nonneg
  grind

/-- At a fixed good scale use all partnered centers, one partner per
center. The covering estimate only needs to hold for actual covers. -/
def Partnered (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (C : List Vector9) (M N D R a : Nat) : Prop :=
  ∃ (B : Type) (L T : B → List Vector9) (volume : K),
    (∀ b, (L b).Sublist C ∧ (T b).Sublist C) ∧
    3 * 2 / 10000000 * (↑(R^7 * a^9) : K) ≤ volume ∧
    (∀ s : List B, (∀ b, ∃ d ∈ s, ∃ x ∈ L b, x ∈ L d) →
      volume ≤ 4 * 3^9 * (s.length : K)) ∧
    ∀ b, LocalCount.Inputs K M R a N D (rectangle (orth id) (L b) (T b))

theorem blocks {C : List Vector9} {M N D R a : Nat}
    (h : Partnered K C M N D R a) : LocalBlocks K C M N D R a := by
  obtain ⟨B,L,T,mass,sub,lower,upper,estimates⟩ := h
  obtain ⟨s,disj,many⟩ := select L (R^7 * a^9) (pow10 12)
    (fun s full => cover_size _ _ mass lower (upper s full)) (power_pos _)
  refine ⟨s.map (fun b => (L b,T b)), ?_, List.pairwise_map.mpr disj, ?_, ?_⟩
  · intro b hb
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    exact sub d
  · rwa [List.length_map]
  · intro b hb
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    exact estimates d

/-- Per-cell integral estimates and a geometric covering inequality.
The final local counts are derived from the normalized arc estimates. -/
def GridEstimates (K : Type) [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K] (C : List Vector9) (N M J : Nat) : Prop :=
  ∃ (F G : Nat → K) (cap : K), cap ≤ 1 ∧ 2 * (128 * (1-cap))^2 = 177^2 ∧
    F 0 ≤ Truncation.c 0 * (1 + 35 / 3000) ∧
    1 / 45 - 2 / 10000000 ≤ F 16 ∧
    (∀ i < 16, Cells.GridStep i (F i) (F (i+1)) (G i)) ∧
    ∀ i < 16, cap + 2 / 10000000 < G i →
      Partnered K C M N (128*M^2) (J^i) (Scales.invS i)

theorem GridEstimates.integrals {C : List Vector9} {N M J : Nat}
    (h : GridEstimates K C N M J) : IntegralEstimates K C N M J := by
  obtain ⟨F,G,cap,le,eqn,initial,final,grid,pairs⟩ := h
  exact ⟨F, G, Cells.missed, cap, le, eqn, initial, final,
    fun i hi => Cells.GridStep.increment hi (grid i hi), fun i _ => Cells.missed_le i,
    fun i hi good => blocks (pairs i hi good)⟩

end PointCount.Centers

namespace PointCount.Paper
open Selection Configuration SieveData Amplification Centers Lean.Grind Std

theorem edges_of_grid {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [OrderedRing K]
    (data : ∀ C : List Vector9, C.Sublist A → cutoff n ≤ C.length →
      GridEstimates K C (pow10 4000000) M J) :
    HeightEdges M (pow10 4000000) u v :=
  from_integrals (K := K) (fun C hC large => (data C hC large).integrals)

end PointCount.Paper
