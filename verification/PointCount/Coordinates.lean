import PointCount.Distance

/-!
Realize the counted configurations in 44 rational coordinates. Squared
distances are computed by summing the 44 squared differences in Rat.
-/

namespace PointCount

open Configuration

private def label (j : Fin 44) : Geometry.Label :=
  Geometry.labels.get (Fin.cast Geometry.dimension.1.symm j)

private theorem labels_eq : (List.finRange 44).map label = Geometry.labels := by
  apply List.ext_getElem (by simp [Geometry.dimension.1])
  intro i hi hj
  rw [List.getElem_map, List.getElem_finRange]
  rfl

/-- The first eight coordinates come from the reflected diagonal, and the
remaining 36 are sums and differences on consecutive upper triangle entries.
The distance formula below assumes a nonzero input vector. -/
def coordinates (x : Vector9) (j : Fin 44) : Rat :=
  Rat.divInt (Geometry.numerator x (label j)) (6 * Geometry.Q x)

/-- The ordinary Euclidean sum of squares over all 44 coordinates. -/
def squaredDistance (p q : Fin 44 → Rat) : Rat :=
  ((List.finRange 44).map fun j => (p j - q j)^2).sum

theorem squaredDistance_self (p : Fin 44 → Rat) : squaredDistance p p = 0 := by
  have zero (s : List (Fin 44)) : (s.map fun j => (p j - p j)^2).sum = 0 := by
    induction s with
    | nil => rfl
    | cons j s ih =>
      rw [List.map_cons, List.sum_cons, ih, Rat.sub_self]
      rw [Rat.pow_succ, Rat.mul_zero, Rat.zero_add]
  exact zero _

private theorem diff_sq {a b : Int} (ha : 0 < a) (hb : 0 < b) (u v : Int) :
    (Rat.divInt u (6*a) - Rat.divInt v (6*b))^2 =
      Rat.divInt ((b*u - a*v)^2) ((6*a*b)^2) := by
  have h6 : (6 : Int) ≠ 0 := by decide
  rw [Rat.divInt_sub_divInt _ _ (Int.mul_ne_zero h6 (Int.ne_of_gt ha))
    (Int.mul_ne_zero h6 (Int.ne_of_gt hb)),
    show u * (6*b) - v * (6*a) = 6 * (b*u - a*v) by grind,
    show 6*a * (6*b) = 6 * (6*a*b) by grind,
    Rat.divInt_mul_left h6, Rat.pow_succ, Rat.pow_one, Rat.divInt_mul_divInt]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem sum_fractions {α : Type} (s : List α) (u : α → Int)
    {d : Int} (hd : d ≠ 0) :
    (s.map fun j => Rat.divInt (u j) d).sum = Rat.divInt (Geometry.total s u) d := by
  unfold Geometry.total
  induction s with
  | nil => simp
  | cons j s ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      Rat.divInt_add_divInt _ _ hd hd, ← Int.add_mul, Rat.divInt_mul_right hd]

theorem squaredDistance_coordinates {x y : Vector9}
    (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    squaredDistance (coordinates x) (coordinates y) =
      (distanceNumerator x y : Rat) / (distanceDenominator x y : Rat) := by
  have px : 0 < Geometry.Q x := dot_pos hx
  have py : 0 < Geometry.Q y := dot_pos hy
  let u := fun j => (Geometry.Q y * Geometry.numerator x j -
    Geometry.Q x * Geometry.numerator y j)^2
  let d := distanceDenominator x y
  have hd : d ≠ 0 := Int.ne_of_gt (pair_geometry hx hy).1
  have eq (j : Fin 44) :
      (coordinates x j - coordinates y j)^2 = Rat.divInt (u (label j)) d :=
    diff_sq px py _ _
  unfold squaredDistance
  simp only [eq]
  change ((List.finRange 44).map ((fun j => Rat.divInt (u j) d) ∘ label)).sum = _
  rw [← List.map_map, labels_eq, sum_fractions _ u hd, Rat.divInt_eq_div]
  rfl

private theorem gram_identity {a b : Int} (ha : 0 < a) (hb : 0 < b) (c : Int) :
    Rat.divInt (72 * a * b * (a * b - c^2)) ((6*a*b)^2) =
    2 - 2 * (c : Rat)^2 / ((a : Rat) * (b : Rat)) := by
  have nz := Int.ne_of_gt (Int.mul_pos ha hb)
  have nz' : (36 : Int) * a * b ≠ 0 :=
    Int.ne_of_gt (Int.mul_pos (Int.mul_pos (by decide) ha) hb)
  have q : Rat.divInt (2*c^2) (a*b) =
      2 * (c : Rat)^2 / ((a : Rat) * (b : Rat)) := by
    rw [Rat.divInt_eq_div, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow,
      Rat.intCast_ofNat]
  rw [← q, show (2 : Rat) = Rat.divInt 2 1 from rfl,
    Rat.divInt_sub_divInt _ _ (by decide) nz,
    show 72 * a * b * (a * b - c^2) = 36 * a * b * (2*(a*b) - 2*c^2*1) by grind,
    show (6*a*b)^2 = 36*a*b*(1*(a*b)) by grind, Rat.divInt_mul_left nz']

theorem squaredDistance_formula {x y : Vector9}
    (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    squaredDistance (coordinates x) (coordinates y) =
      2 - 2 * (dot x y : Rat)^2 / ((dot x x : Rat) * (dot y y : Rat)) := by
  rw [squaredDistance_coordinates hx hy, ← Rat.divInt_eq_div, distanceNumerator,
    Geometry.distance_identity]
  exact gram_identity (a := Geometry.Q x) (b := Geometry.Q y) (dot_pos hx) (dot_pos hy)
    (Geometry.dot x y)

private theorem div_eq {a d : Int} (h : 0 < d) (k : Int) :
    (a : Rat) / (d : Rat) = (k : Rat) ↔ a = k*d := by
  have nz := Rat.ne_of_gt (Rat.intCast_pos.mpr h)
  constructor
  · intro eq
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, ← eq, Rat.div_mul_cancel nz]
  · intro eq
    rw [eq, Rat.intCast_mul, Rat.mul_div_cancel nz]

private theorem div_le {a d : Int} (h : 0 < d) (k : Int) :
    (a : Rat) / (d : Rat) ≤ (k : Rat) ↔ a ≤ k*d := by
  rw [← Rat.not_lt, Rat.lt_div_iff (Rat.intCast_pos.mpr h),
    ← Rat.intCast_mul, Rat.intCast_lt_intCast, Int.not_lt]

private theorem div_pos {x y : Vector9} (h : 0 < distanceDenominator x y)
    (ne : distanceNumerator x y ≠ 0) :
    0 < (distanceNumerator x y : Rat) / (distanceDenominator x y : Rat) := by
  have nonneg (s : List Geometry.Label) (f : Geometry.Label → Int) :
      0 ≤ Geometry.total s (fun l => (f l)^2) := by
    unfold Geometry.total
    induction s with
    | nil => exact Int.le_refl _
    | cons l s ih =>
      rw [List.map_cons, List.sum_cons]
      exact Int.add_nonneg (Int.sq_nonneg _) ih
  have nn : 0 ≤ distanceNumerator x y :=
    nonneg Geometry.labels (fun l => Geometry.Q y * Geometry.numerator x l -
      Geometry.Q x * Geometry.numerator y l)
  rw [Rat.lt_div_iff (Rat.intCast_pos.mpr h), Rat.zero_mul, Rat.intCast_pos]
  omega

theorem squaredDistance_two {x y : Vector9}
    (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    squaredDistance (coordinates x) (coordinates y) = 2 ↔ DiameterPair x y := by
  rw [squaredDistance_coordinates hx hy]
  simpa only [Rat.intCast_ofNat, DiameterPair] using
    (div_eq (a := distanceNumerator x y) (pair_geometry hx hy).1 2)

theorem squaredDistance_orthogonal {x y : Vector9}
    (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    squaredDistance (coordinates x) (coordinates y) = 2 ↔ dot x y = 0 :=
  (squaredDistance_two hx hy).trans (pair_geometry hx hy).2.2.1

/-- The listed points are distinct. All squared distances are at most two,
every 45-coloring has a monochromatic pair attaining two, and no two
disjoint lists of ten distinct points attain two at all cross pairs. -/
theorem tuple_coordinates {α : Type} [DecidableEq α] {u t : List α} (hu : u.Nodup)
    {v : α → Vector9} {m : Nat} (positive : 0 < m)
    (nz : ∀ i ∈ u, v i ≠ fun _ => 0)
    (sep : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ¬SameLine (v i) (v j))
    (mem : t ∈ tuples u v m) :
    let p := coordinates ∘ v ∘ t.get
    t.length = m ∧ Function.Injective p ∧
    (∀ i j, squaredDistance (p i) (p j) ≤ 2 ∧ (i ≠ j → 0 < squaredDistance (p i) (p j))) ∧
    (∀ col : Fin t.length → Fin 45, ∃ i j, i ≠ j ∧ col i = col j ∧
      squaredDistance (p i) (p j) = 2) ∧
    ¬ ∃ s r, TenEach s r ∧ ∀ i ∈ s, ∀ j ∈ r, squaredDistance (p i) (p j) = 2 := by
  obtain ⟨len,dist,mono,free⟩ := tuple_geometry hu positive nz sep mem
  have sub : t ⊆ u := ((BooleanCount.mem_ordered hu).mp mem).2.2.1
  have pos (i : Fin t.length) := nz (t.get i) (sub (t.get_mem i))
  let p := coordinates ∘ v ∘ t.get
  have bounds (i j : Fin t.length) :
      squaredDistance (p i) (p j) ≤ 2 ∧ (i ≠ j → 0 < squaredDistance (p i) (p j)) := by
    obtain ⟨d,le,ne⟩ := dist i j
    unfold p Function.comp
    rw [squaredDistance_coordinates (pos i) (pos j)]
    refine ⟨?_, fun neq => div_pos d (ne neq)⟩
    simpa only [Rat.intCast_ofNat, Function.comp_def] using (div_le d 2).mpr le
  refine ⟨len, ?_, bounds, ?_, ?_⟩
  · intro i j eq
    apply Classical.byContradiction
    intro ne
    have h := (bounds i j).2 ne
    change p i = p j at eq
    rw [eq, squaredDistance_self] at h
    exact Rat.lt_irrefl h
  · intro col
    obtain ⟨i,j,ne,eq,h⟩ := mono col
    exact ⟨i,j,ne,eq,(squaredDistance_two (pos i) (pos j)).mpr h⟩
  · rintro ⟨s,r,side,all⟩
    exact free ⟨s,r,side,fun i hi j hj =>
      (squaredDistance_two (pos i) (pos j)).mp (all i hi j hj)⟩

end PointCount
