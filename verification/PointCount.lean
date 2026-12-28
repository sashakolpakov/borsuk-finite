import PointCount.Rational
import PointCount.Geometry
import PointCount.Truncation

/-!
The quantitative dimension-44 argument. PointCount.rational_count bounds
the number of tuples from a finite list, conditional on the sieve size,
the forbidden support count and the record estimates in the paper.
The geometric conclusion below holds for every tuple counted that way.
-/
namespace PointCount
open Configuration

/-- Squared distance of the rational images, multiplied by (6 Q(x) Q(y))². -/
def distanceNumerator (x y : Vector9) : Int :=
  Geometry.total Geometry.labels (fun i =>
    (Geometry.Q y * Geometry.numerator x i - Geometry.Q x * Geometry.numerator y i)^2)

def distanceDenominator (x y : Vector9) : Int := (6 * Geometry.Q x * Geometry.Q y)^2

theorem pair_geometry {x y : Vector9} (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    0 < distanceDenominator x y ∧
    distanceNumerator x y ≤ 2 * distanceDenominator x y ∧
    (distanceNumerator x y = 2 * distanceDenominator x y ↔ dot x y = 0) ∧
    (distanceNumerator x y = 0 ↔ SameLine x y) := by
  have px : 0 < Geometry.Q x := dot_pos hx
  have py : 0 < Geometry.Q y := dot_pos hy
  have pos := Int.mul_pos (Int.mul_pos (show (0 : Int) < 6 by decide) px) py
  have pos' := Int.mul_pos (Int.mul_pos (show (0 : Int) < 72 by decide) px) py
  have h := Geometry.diameter_bound x y px py
  refine ⟨?_, h.1, h.2, ?_⟩
  · unfold distanceDenominator
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using Int.mul_pos pos pos
  · unfold distanceNumerator
    rw [Geometry.distance_identity, Int.mul_eq_zero, or_iff_right (Int.ne_of_gt pos')]
    exact gramGap_zero_iff hx hy

def DiameterPair (x y : Vector9) : Prop :=
  distanceNumerator x y = 2 * distanceDenominator x y

/-- With distinct nonzero projective inputs every counted sample has distinct
rational images. Every 45-coloring has a monochromatic pair at squared
distance two, and no two disjoint ten-element lists realize every cross
distance at that value. -/
theorem tuple_geometry {α : Type} [DecidableEq α] {u t : List α} (hu : u.Nodup)
    {v : α → Vector9} {m : Nat} (positive : 0 < m)
    (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    (mem : t ∈ tuples u v m) :
    let x := v ∘ t.get
    t.length = m ∧
    (∀ i j, 0 < distanceDenominator (x i) (x j) ∧
        distanceNumerator (x i) (x j) ≤ 2 * distanceDenominator (x i) (x j) ∧
        (i ≠ j → distanceNumerator (x i) (x j) ≠ 0)) ∧
    (∀ col : Fin t.length → Fin 45, ∃ i j, i ≠ j ∧ col i = col j ∧ DiameterPair (x i) (x j)) ∧
    ¬ ∃ s r, TenEach s r ∧ ∀ i ∈ s, ∀ j ∈ r, DiameterPair (x i) (x j) := by
  obtain ⟨len, distinct, noBip, noCol⟩ := tuple_obstruction hu positive nz sep mem
  have sub : t ⊆ u := ((BooleanCount.mem_ordered hu).mp mem).2.2.1
  have pos (i : Fin t.length) := nz (t.get i) (sub (t.get_mem i))
  have edge (i j : Fin t.length) := (pair_geometry (pos i) (pos j)).2.2.1
  refine ⟨len, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨d, le, _, zero⟩ := pair_geometry (pos i) (pos j)
    exact ⟨d, le, fun ne eq => distinct i j ne (zero.mp eq)⟩
  · intro col
    apply Classical.byContradiction
    intro h
    apply noCol
    exact ⟨col, fun i j ne perp same => h ⟨i, j, ne, same, (edge i j).mpr perp⟩⟩
  · rintro ⟨s, r, side, all⟩
    exact noBip ⟨s, r, side, fun i hi j hj => (edge i j).mp (all i hi j hj)⟩

end PointCount
