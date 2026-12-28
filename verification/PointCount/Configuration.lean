import Std

/-!
For integer representatives of rational lines the three configuration tests imply
projective distinctness, the 45-color obstruction and the exclusion of K₁₀,₁₀.
The tests on the tuple are inputs. This argument does not count such tuples.
-/

namespace Configuration

abbrev Vector9 := Fin 9 → Int

def dot (x y : Vector9) : Int :=
  ((List.finRange 9).map (fun i => x i * y i)).sum

/-- Product of squared dot products over the unordered pairs of positions in a list. -/
def incidence {α : Type} (x : α → Vector9) : List α → Int
  | [] => 1
  | i :: rest =>
    (rest.map (fun j => dot (x i) (x j) ^ 2)).prod * incidence x rest

private theorem row_zero {α : Type} (f : α → Int) (s : List α)
    (h : (s.map (fun j => f j ^ 2)).prod = 0) : ∃ j ∈ s, f j = 0 := by
  induction s with
  | nil => simp at h
  | cons j s ih =>
    rw [List.map_cons, List.prod_cons, Int.mul_eq_zero] at h
    rcases h with h | h
    · rw [Int.pow_succ, Int.pow_succ, Int.mul_eq_zero] at h
      exact ⟨j, List.mem_cons.mpr (.inl rfl), by simpa using h⟩
    · obtain ⟨a, ha, hz⟩ := ih h
      exact ⟨a, List.mem_cons.mpr (.inr ha), hz⟩

theorem perpendicular_pair {α : Type} (x : α → Vector9) (s : List α)
    (distinct : s.Nodup) (vanishes : incidence x s = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ dot (x i) (x j) = 0 := by
  induction s with
  | nil => simp [incidence] at vanishes
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp distinct
    rw [incidence, Int.mul_eq_zero] at vanishes
    rcases vanishes with h | h
    · obtain ⟨j, hj, hz⟩ := row_zero (fun j => dot (x a) (x j)) s h
      exact ⟨a, List.mem_cons.mpr (.inl rfl), j, List.mem_cons.mpr (.inr hj),
        fun eq => ha (eq ▸ hj), hz⟩
    · obtain ⟨i, hi, j, hj, ne, hz⟩ := ih hs h
      exact ⟨i, List.mem_cons.mpr (.inr hi), j, List.mem_cons.mpr (.inr hj), ne, hz⟩

-- Repeatedly split off the last color. Sublist preserves the original order.
private theorem monochromatic {α : Type} (c : α → Nat) (q k : Nat) (s : List α)
    (bound : ∀ i ∈ s, c i < q) (large : q * (k - 1) < s.length) :
    ∃ t : List α, t.Sublist s ∧ t.length = k ∧ ∀ i ∈ t, ∀ j ∈ t, c i = c j := by
  induction q generalizing s with
  | zero =>
    cases s with
    | nil => simp at large
    | cons i s => exact False.elim (Nat.not_lt_zero _ (bound i (by simp)))
  | succ q ih =>
    let p := fun i => c i == q
    by_cases h : k ≤ (s.filter p).length
    · refine ⟨(s.filter p).take k, (List.take_sublist _ _).trans List.filter_sublist,
        (List.length_take).trans (Nat.min_eq_left h), ?_⟩
      intro i hi j hj
      have ei : c i = q := eq_of_beq (List.mem_filter.mp (List.mem_of_mem_take hi)).2
      have ej : c j = q := eq_of_beq (List.mem_filter.mp (List.mem_of_mem_take hj)).2
      exact ei.trans ej.symm
    · have len := (List.filter_append_perm p s).length_eq
      rw [List.length_append] at len
      rw [Nat.succ_mul] at large
      have lower : ∀ i ∈ s.filter (fun a => !p a), c i < q := by
        intro i hi
        obtain ⟨hm, hn⟩ := List.mem_filter.mp hi
        have := bound i hm
        simp [p] at hn
        omega
      obtain ⟨t, ht, size, same⟩ := ih _ lower (by omega)
      exact ⟨t, ht.trans List.filter_sublist, size, same⟩

/-- Each k-subset is listed in its order in finRange. Only one equation per subset
is required. No condition on the other dot products is needed. -/
theorem color_collision {m q k : Nat} (x : Fin m → Vector9)
    (equations : ∀ s : List (Fin m), s.Sublist (List.finRange m) →
      s.length = k → incidence x s = 0)
    (large : q * (k - 1) < m) (color : Fin m → Fin q) :
    ∃ i j, i ≠ j ∧ color i = color j ∧ dot (x i) (x j) = 0 := by
  obtain ⟨t, ht, size, same⟩ := monochromatic (fun i => (color i).val)
    q k (List.finRange m) (fun i _ => (color i).isLt) (by simpa using large)
  obtain ⟨i, hi, j, hj, ne, hz⟩ := perpendicular_pair x t
    (ht.nodup (List.nodup_finRange m)) (equations t ht size)
  exact ⟨i, j, ne, Fin.ext (same i hi j hj), hz⟩

/-- At k = ceil(m/45), the perpendicularity graph has no proper 45-coloring. -/
theorem no_45_coloring {m : Nat} (positive : 0 < m) (x : Fin m → Vector9)
    (equations : ∀ s : List (Fin m), s.Sublist (List.finRange m) →
      s.length = (m + 44) / 45 → incidence x s = 0) :
    ¬ ∃ color : Fin m → Fin 45, ∀ i j, i ≠ j → dot (x i) (x j) = 0 → color i ≠ color j := by
  rintro ⟨color, proper⟩
  obtain ⟨i, j, ne, same, hz⟩ := color_collision x equations (by omega) color
  exact proper i j ne hz same

/- The open condition for distinctness, with the norm denominators cleared. -/

private theorem sum_nonnegative {α : Type} (s : List α) (f : α → Int)
    (h : ∀ a, 0 ≤ f a) : 0 ≤ (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih => exact Int.add_nonneg (h a) ih

private theorem sum_zero_iff {α : Type} (s : List α) (f : α → Int)
    (h : ∀ a, 0 ≤ f a) : (s.map f).sum = 0 ↔ ∀ a ∈ s, f a = 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.sum_cons, List.forall_mem_cons, ← ih]
    have := sum_nonnegative s f h
    have := h a
    omega

private theorem dot_self_zero (x : Vector9) : dot x x = 0 ↔ x = fun _ => 0 := by
  unfold dot
  rw [sum_zero_iff _ _ (fun a => by simpa [Int.pow_succ] using Int.sq_nonneg (x a))]
  constructor
  · intro h
    funext a
    simpa [Int.mul_eq_zero] using h a (List.mem_finRange a)
  · intro h
    simp [h]

theorem dot_pos {x : Vector9} (hx : x ≠ fun _ => 0) : 0 < dot x x := by
  have hn : 0 ≤ dot x x := sum_nonnegative _ _ (fun a => by
    simpa [Int.pow_succ] using Int.sq_nonneg (x a))
  have := mt (dot_self_zero x).mp hx
  omega

private theorem dot_comm (x y : Vector9) : dot x y = dot y x := by
  simp only [dot, Int.mul_comm]

private theorem dot_sub (a b : Int) (x y z : Vector9) :
    dot (fun j => a * x j - b * y j) z = a * dot x z - b * dot y z := by
  unfold dot
  induction List.finRange 9 with
  | nil => simp
  | cons j s ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- Equality of rational lines by clearing the numerator and denominator of a scale. -/
def SameLine (x y : Vector9) : Prop :=
  ∃ a b : Int, a ≠ 0 ∧ b ≠ 0 ∧ ∀ j, a * x j = b * y j

def gramGap (x y : Vector9) : Int := dot x x * dot y y - dot x y ^ 2

theorem gramGap_zero_iff {x y : Vector9} (hx : x ≠ fun _ => 0) (hy : y ≠ fun _ => 0) :
    gramGap x y = 0 ↔ SameLine x y := by
  have nx : dot x x ≠ 0 := mt (dot_self_zero x).mp hx
  have ny : dot y y ≠ 0 := mt (dot_self_zero y).mp hy
  constructor
  · intro h
    have xy : dot x y ≠ 0 := by
      intro hz
      simp [gramGap, hz, Int.mul_eq_zero, nx, ny] at h
    let z : Vector9 := fun j => dot x y * x j - dot x x * y j
    have zz : dot z z = 0 := by
      have zx : dot z x = 0 := by
        rw [dot_sub (dot x y) (dot x x) x y x, dot_comm y x]
        grind
      have zy : dot z y = 0 := by
        rw [dot_sub (dot x y) (dot x x) x y y]
        unfold gramGap at h
        grind
      rw [dot_sub (dot x y) (dot x x) x y z,
        dot_comm x z, dot_comm y z, zx, zy]
      simp
    exact ⟨dot x y, dot x x, xy, nx, fun j =>
      Int.sub_eq_zero.mp (congrFun ((dot_self_zero z).mp zz) j)⟩
  · rintro ⟨a, b, ha, _, eq⟩
    have rel (z : Vector9) : a * dot x z - b * dot y z = 0 := by
      rw [← dot_sub]
      simp [eq, dot]
      exact (sum_zero_iff _ (fun _ => 0) (by simp)).mpr (by simp)
    have rx := rel x
    rw [dot_comm y x] at rx
    have ry := rel y
    apply Int.eq_of_mul_eq_mul_left ha
    unfold gramGap
    grind

/-- Product of the cleared factors 1 - d_ij over unordered pairs. -/
def separation {α : Type} (x : α → Vector9) : List α → Int
  | [] => 1
  | i :: rest => (rest.map (fun j => gramGap (x i) (x j))).prod * separation x rest

private theorem prod_nonzero_iff {α : Type} (s : List α) (f : α → Int) :
    (s.map f).prod ≠ 0 ↔ ∀ a ∈ s, f a ≠ 0 := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.map_cons, List.prod_cons, Ne, Int.mul_eq_zero,
                        not_or, List.forall_mem_cons, ← ih]

private theorem separated {α : Type} (x : α → Vector9) (nz : ∀ i, x i ≠ fun _ => 0)
    (s : List α) (unique : s.Nodup) :
    separation x s ≠ 0 ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬SameLine (x i) (x j) := by
  induction s with
  | nil => simp [separation]
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp unique
    have mul (u v : Int) : u * v ≠ 0 ↔ u ≠ 0 ∧ v ≠ 0 := by simp [Int.mul_eq_zero]
    rw [separation, mul, prod_nonzero_iff, ih hs]
    simp only [Ne, gramGap_zero_iff (nz _) (nz _)]
    have symm (u v : Vector9) : SameLine u v → SameLine v u := by
      rintro ⟨r, t, hr, ht, h⟩
      exact ⟨t, r, ht, hr, fun j => (h j).symm⟩
    simp only [List.forall_mem_cons]
    grind

theorem separation_iff {m : Nat} (x : Fin m → Vector9) (nz : ∀ i, x i ≠ fun _ => 0) :
    separation x (List.finRange m) ≠ 0 ↔ ∀ i j, i ≠ j → ¬SameLine (x i) (x j) := by
  simpa [List.mem_finRange] using separated x nz _ (List.nodup_finRange m)

/- Clear all denominators in the cross sum by the square of the product of all Q_i.
The coefficient of dot(x_i, x_j)^2 is the product of the two cofactors below. -/

def cofactor {m : Nat} (x : Fin m → Vector9) (i : Fin m) : Int :=
  ((List.finRange m).map (fun j => if i = j then 1 else dot (x j) (x j))).prod

theorem cofactor_identity {m : Nat} (x : Fin m → Vector9) (i : Fin m) :
    dot (x i) (x i) * cofactor x i =
      ((List.finRange m).map (fun j => dot (x j) (x j))).prod := by
  unfold cofactor
  have mem := List.mem_finRange i
  have uniq := List.nodup_finRange m
  generalize List.finRange m = s at *
  induction s with
  | nil => simp at mem
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp uniq
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    rcases List.mem_cons.mp mem with h | h
    · subst a
      have same : s.map (fun j => if i = j then (1 : Int) else dot (x j) (x j)) =
          s.map (fun j => dot (x j) (x j)) :=
        List.map_congr_left (fun j hj => ite_eq_right (fun e : i = j => ha (e ▸ hj)))
      simp [same]
    · have ne : i ≠ a := fun e => ha (e ▸ h)
      rw [ite_eq_right ne, Int.mul_left_comm, ih h hs]

private theorem cofactor_pos {m : Nat} (x : Fin m → Vector9)
    (nz : ∀ i, x i ≠ fun _ => 0) (i : Fin m) : 0 < cofactor x i := by
  unfold cofactor
  induction List.finRange m with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons]
    apply Int.mul_pos _ ih
    split
    · decide
    · exact dot_pos (nz a)

def clearedCross {m : Nat} (x : Fin m → Vector9) (s t : List (Fin m)) : Int :=
  (s.map (fun i => (t.map (fun j =>
    cofactor x i * cofactor x j * dot (x i) (x j) ^ 2)).sum)).sum

theorem clearedCross_zero_iff {m : Nat} (x : Fin m → Vector9)
    (nz : ∀ i, x i ≠ fun _ => 0) (s t : List (Fin m)) :
    clearedCross x s t = 0 ↔ ∀ i ∈ s, ∀ j ∈ t, dot (x i) (x j) = 0 := by
  have term (i j : Fin m) :
      0 ≤ cofactor x i * cofactor x j * dot (x i) (x j) ^ 2 :=
    Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (cofactor_pos x nz i) (cofactor_pos x nz j)))
      (Int.sq_nonneg _)
  have cf (i : Fin m) : cofactor x i ≠ 0 := Int.ne_of_gt (cofactor_pos x nz i)
  unfold clearedCross
  rw [sum_zero_iff _ _ (fun i => sum_nonnegative t _ (term i))]
  refine forall_congr' (fun i => forall_congr' (fun _ => ?_))
  rw [sum_zero_iff t _ (term i)]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul,
    Int.mul_eq_zero, cf, false_or, or_self]

def TenEach {m : Nat} (s t : List (Fin m)) : Prop :=
  s.length = 10 ∧ t.length = 10 ∧ (s ++ t).Nodup

def HasBiclique {m : Nat} (x : Fin m → Vector9) : Prop :=
  ∃ s t, TenEach s t ∧ ∀ i ∈ s, ∀ j ∈ t, dot (x i) (x j) = 0

theorem cross_open_iff {m : Nat} (x : Fin m → Vector9) (nz : ∀ i, x i ≠ fun _ => 0) :
    (∀ s t, TenEach s t → clearedCross x s t ≠ 0) ↔ ¬ HasBiclique x := by
  simp only [HasBiclique, Ne, clearedCross_zero_iff x nz, not_exists, not_and]

/-- Integer representatives satisfying the three tests in the manuscript give
distinct rational lines whose perpendicularity graph has no K₁₀,₁₀ and no
proper 45-coloring. Both sides of a biclique may have internal edges. -/
theorem configuration_conclusion {m : Nat} (positive : 0 < m) (x : Fin m → Vector9)
    (nz : ∀ i, x i ≠ fun _ => 0)
    (distinct : separation x (List.finRange m) ≠ 0)
    (equations : ∀ s : List (Fin m), s.Sublist (List.finRange m) →
      s.length = (m + 44) / 45 → incidence x s = 0)
    (cross : ∀ s t, TenEach s t → clearedCross x s t ≠ 0) :
    (∀ i j, i ≠ j → ¬SameLine (x i) (x j)) ∧ ¬HasBiclique x ∧
    ¬ ∃ color : Fin m → Fin 45, ∀ i j, i ≠ j → dot (x i) (x j) = 0 → color i ≠ color j :=
  ⟨(separation_iff x nz).mp distinct, (cross_open_iff x nz).mp cross,
   no_45_coloring positive x equations⟩

end Configuration
