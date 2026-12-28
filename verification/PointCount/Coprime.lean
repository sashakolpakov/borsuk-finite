import Std

/-!
An elementary lower bound for the number of primitive positive pairs
in a square. We cover the complement by one square for each common
divisor, then bound the sum of their sizes by telescoping.
-/

namespace PointCount.Coprime

private def rectangle (a b : List Nat) : List (Nat × Nat) :=
  a.flatMap (fun i => b.map (fun j => (i,j)))

private theorem mem_rectangle {a b : List Nat} {i j : Nat} :
    (i,j) ∈ rectangle a b ↔ i ∈ a ∧ j ∈ b := by
  simp [rectangle]

private theorem length_rectangle (a b : List Nat) :
    (rectangle a b).length = a.length * b.length := by
  induction a with
  | nil => simp [rectangle]
  | cons i a ih =>
    rw [rectangle, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact congrArg (· + b.length) ih

private theorem nodup_rectangle {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup) :
    (rectangle a b).Nodup := by
  induction a with
  | nil => simp [rectangle]
  | cons i a ih =>
    obtain ⟨hi, ha⟩ := List.nodup_cons.mp ha
    rw [rectangle, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih ha, ?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) hb
    · intro x hx y hy h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      subst y
      exact hi (mem_rectangle.mp hy).1

private def square (L d : Nat) : List (Nat × Nat) :=
  let a := List.range' d (L/d) d
  rectangle a a

private theorem length_square (L d : Nat) :
    (square L d).length = (L/d) * (L/d) := by
  simp [square, length_rectangle]

private theorem mem_unit_square {L i j : Nat} :
    (i,j) ∈ square L 1 ↔ 1 ≤ i ∧ i ≤ L ∧ 1 ≤ j ∧ j ≤ L := by
  simp only [square, mem_rectangle, List.mem_range'_1, Nat.div_one]
  omega

/-- The ordered coprime pairs in [1,L]², in lexicographic order. -/
def pairs (L : Nat) : List (Nat × Nat) :=
  (square L 1).filter (fun x => decide (x.1.gcd x.2 = 1))

theorem pairs_nodup (L : Nat) : (pairs L).Nodup :=
  List.Nodup.sublist List.filter_sublist
    (nodup_rectangle (List.nodup_range' 1) (List.nodup_range' 1))

theorem pairs_spec {L i j : Nat} :
    (i,j) ∈ pairs L ↔ 1 ≤ i ∧ i ≤ L ∧ 1 ≤ j ∧ j ≤ L ∧ i.gcd j = 1 := by
  simp only [pairs, List.mem_filter, mem_unit_square, decide_eq_true_eq, and_assoc]

private theorem mem_multiples {L d i : Nat} (hd : 0 < d)
    (hi : 1 ≤ i) (hiL : i ≤ L) (h : d ∣ i) :
    i ∈ List.range' d (L/d) d := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => simp at hi
  | succ k =>
    apply List.mem_range'.mpr
    refine ⟨k, ?_, by rw [Nat.mul_succ, Nat.add_comm]⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hiL)

/-- A cover with multiplicities. The last divisor in the list is n+2. -/
private def cover (L : Nat) : Nat → List (Nat × Nat)
  | 0 => square L 2
  | n+1 => cover L n ++ square L (n+3)

private theorem mem_cover {L d n : Nat} (hd : 2 ≤ d) (hu : d ≤ n+2) :
    square L d ⊆ cover L n := by
  induction n with
  | zero =>
    rw [show d = 2 by omega, cover]
    exact List.Subset.refl _
  | succ n ih =>
    intro x hx
    rw [cover, List.mem_append]
    by_cases h : d = n + 3
    · exact .inr (h ▸ hx)
    · exact .inl (ih (by omega) hx)

private theorem covers (L : Nat) : square L 1 ⊆ pairs L ++ cover L L := by
  rintro ⟨i,j⟩ h
  obtain ⟨hi, hiL, hj, hjL⟩ := mem_unit_square.mp h
  rw [List.mem_append]
  by_cases hd : i.gcd j = 1
  · exact .inl (pairs_spec.mpr ⟨hi, hiL, hj, hjL, hd⟩)
  · have pos := Nat.gcd_pos_of_pos_left j hi
    have le := Nat.gcd_le_left j hi
    right
    apply mem_cover (d := i.gcd j) (by omega) (by omega)
    exact mem_rectangle.mpr ⟨mem_multiples pos hi hiL (Nat.gcd_dvd_left _ _),
      mem_multiples pos hj hjL (Nat.gcd_dvd_right _ _)⟩

private theorem divisor_square (L d : Nat) (hd : 0 < d) :
    (L/d) * (L/d) ≤ L*L / (d*d) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hd hd)).mpr
  calc
    _ = (L/d * d) * (L/d * d) := by ac_rfl
    _ ≤ L * L := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- Floor arithmetic for the contribution at divisor d+1. This puts the
boundary terms on opposite sides to avoid any rounding loss. -/
private theorem telescope (L d : Nat) (hd : 0 < d) :
    (square L (d+1)).length + L*L / (d+1) ≤ L*L / d := by
  rw [length_square]
  have step : (L/(d+1)) * (L/(d+1)) * (d+1) ≤ L*L / (d+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr
    rw [Nat.mul_assoc]
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos d))).mp
      (divisor_square L (d+1) (Nat.succ_pos d))
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.add_mul]
  have le := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ d)) step
  calc
    _ ≤ L*L / (d+1) + L*L / (d+1) * d := Nat.add_le_add_right le _
    _ = L*L / (d+1) * (d+1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ L*L := Nat.div_mul_le_self _ _

private theorem cover_size (L n : Nat) :
    (cover L n).length + L*L / (n+2) ≤ L*L / 4 + L*L / 2 := by
  induction n with
  | zero =>
    rw [cover, length_square]
    exact Nat.add_le_add_right (divisor_square L 2 (by decide)) _
  | succ n ih =>
    rw [cover, List.length_append, Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (telescope L (n+2) (by omega)) _) ih

/-- At least a quarter of all ordered pairs are coprime. This includes
L = 0, when both sides vanish. -/
theorem pairs_large (L : Nat) : L*L ≤ 4*(pairs L).length := by
  have nd : (square L 1).Nodup :=
    nodup_rectangle (List.nodup_range' 1) (List.nodup_range' 1)
  have count := nd.length_le_of_subset (covers L)
  rw [length_square, Nat.div_one, List.length_append] at count
  have size := Nat.le_trans (Nat.le_add_right _ _) (cover_size L L)
  omega

end PointCount.Coprime
