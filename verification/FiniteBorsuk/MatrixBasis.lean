module

public import FiniteBorsuk.MatrixGrid

/-!
# Integer pivot bases for rational matrix spaces

Eliminate one generator at a time over the integers. At each step the
old pivots have a common nonzero integer value. When the remainder of
the next generator is nonzero, bordering the system gives a new common
pivot without division. A final multiplication puts a positive integer
at every pivot.
-/

@[expose] public noncomputable section

open Matrix Submodule
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {k h m D : ℕ}

abbrev IntSquare (k : ℕ) := Matrix (Fin k) (Fin k) ℤ

private def liftInt (X : IntSquare k) : Mat k k :=
  Matrix.of fun i j => (X i j : ℝ)

private theorem lift_sub (X Y : IntSquare k) :
    liftInt (X - Y) = liftInt X - liftInt Y := by
  ext i j
  simp [liftInt]

private theorem lift_mul (a : ℤ) (X : IntSquare k) :
    liftInt (a • X) = (a : ℝ) • liftInt X := by
  ext i j
  simp [liftInt, Matrix.smul_apply]

private theorem lift_sum (A : Equations k h) :
    liftInt (∑ i, A i) = ∑ i, liftInt (A i) := by
  ext i j
  simp [liftInt, Matrix.sum_apply]

private abbrev space (A : Equations k h) := Submodule.span ℝ (Set.range (realFamily A))

private theorem mem_space (A : Equations k h) (i : Fin h) : liftInt (A i) ∈ space A :=
  Submodule.subset_span (Set.mem_range_self i)

private theorem space_le (A : Equations k h) (E : Submodule ℝ (Mat k k))
    (he : ∀ i, liftInt (A i) ∈ E) : space A ≤ E := by
  apply Submodule.span_le.mpr
  rintro X ⟨i, rfl⟩
  exact he i

private theorem divide_mem {E : Submodule ℝ (Mat k k)} {X : IntSquare k}
    {a : ℤ} (ha : a ≠ 0) (hm : liftInt (a • X) ∈ E) : liftInt X ∈ E := by
  rw [lift_mul] at hm
  exact (E.smul_mem_iff (show (a : ℝ) ≠ 0 by exact_mod_cast ha)).mp hm

private def Signed (A : Equations k h) (d : ℤ) (r s : Fin h → Fin k) : Prop :=
  ∀ i j, A j (r i) (s i) = if j = i then d else 0

section Elimination

variable (A : Equations k h) (d : ℤ) (r s : Fin h → Fin k) (X : IntSquare k)

private def rowSum := ∑ i : Fin h, X (r i) (s i) • A i

private def remainder := d • X - rowSum A r s X

private theorem rem_vanish (hp : Signed A d r s) (i : Fin h) :
    remainder A d r s X (r i) (s i) = 0 := by
  unfold Signed at hp
  simp only [remainder, rowSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, hp]
  simp [mul_comm]

private theorem rowSum_mem {E : Submodule ℝ (Mat k k)} (hA : space A ≤ E) :
    liftInt (rowSum A r s X) ∈ E := by
  unfold rowSum
  rw [lift_sum]
  refine E.sum_mem fun i _ => ?_
  rw [lift_mul]
  exact E.smul_mem _ (hA (mem_space _ _))

private theorem rem_mem {E : Submodule ℝ (Mat k k)} (hA : space A ≤ E)
    (hX : liftInt X ∈ E) : liftInt (remainder A d r s X) ∈ E := by
  rw [remainder, lift_sub, lift_mul]
  exact E.sub_mem (E.smul_mem _ hX) (rowSum_mem A r s X hA)

private theorem mem_of_rem {E : Submodule ℝ (Mat k k)} (hd : d ≠ 0) (hA : space A ≤ E)
    (hY : liftInt (remainder A d r s X) ∈ E) : liftInt X ∈ E := by
  apply divide_mem hd
  rw [remainder, lift_sub] at hY
  exact (E.sub_mem_iff_left (rowSum_mem A r s X hA)).mp hY

variable (Y : IntSquare k) (p q : Fin k)

private def border : Equations k (h+1) :=
  Fin.cons (d • Y) (fun i : Fin h => Y p q • A i - A i p q • Y)

private theorem border_signed (hp : Signed A d r s) (hz : ∀ i, Y (r i) (s i) = 0) :
    Signed (border A d Y p q) (d * Y p q) (Fin.cons p r) (Fin.cons q s) := by
  unfold Signed at hp
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  all_goals simp only [border, Fin.cons_zero, Fin.cons_succ, Matrix.sub_apply, Matrix.smul_apply, hz, hp]
  all_goals simp [mul_comm, mul_ite, Ne.symm (Fin.succ_ne_zero _)]
private theorem border_le {E : Submodule ℝ (Mat k k)}
    (hA : space A ≤ E) (hY : liftInt Y ∈ E) : space (border A d Y p q) ≤ E := by
  apply space_le
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [border, Fin.cons_zero, lift_mul]
    exact E.smul_mem _ hY
  | succ i =>
    rw [border, Fin.cons_succ, lift_sub, lift_mul, lift_mul]
    exact E.sub_mem (E.smul_mem _ (hA (mem_space _ _))) (E.smul_mem _ hY)

private theorem mem_border (hd : d ≠ 0) :
    liftInt Y ∈ space (border A d Y p q) := by
  apply divide_mem hd
  simpa only [border, Fin.cons_zero] using mem_space (border A d Y p q) 0

private theorem le_border (hd : d ≠ 0) (he : Y p q ≠ 0) :
    space A ≤ space (border A d Y p q) := by
  let E := space (border A d Y p q)
  apply space_le
  intro i
  apply divide_mem he
  have hi := mem_space (border A d Y p q) i.succ
  change liftInt (Y p q • A i - A i p q • Y) ∈ E at hi
  rw [lift_sub, lift_mul (A i p q)] at hi
  exact (E.sub_mem_iff_left (E.smul_mem _ (mem_border A d Y p q hd))).mp hi

end Elimination

private def tailFamily (F : Equations k (m+1)) : Equations k m := fun i => F i.succ

private theorem family_le (F : Equations k (m+1)) (E : Submodule ℝ (Mat k k))
    (h0 : liftInt (F 0) ∈ E) (ht : space (tailFamily F) ≤ E) :
    space F ≤ E := by
  apply space_le
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact ht (mem_space (tailFamily F) i)

private theorem eliminate (F : Equations k m) :
    ∃ h ≤ m, ∃ (A : Equations k h) (d : ℤ) (r s : Fin h → Fin k),
      d ≠ 0 ∧ Signed A d r s ∧ space A = space F := by
  induction m with
  | zero =>
    exact ⟨0, le_rfl, F, 1, Fin.elim0, Fin.elim0, one_ne_zero, fun i => Fin.elim0 i, rfl⟩
  | succ m ih =>
    obtain ⟨h, hh, A, d, r, s, hd, hp, he⟩ := ih (tailFamily F)
    have hA : space A ≤ space F := he.le.trans
      (space_le _ _ (fun i => mem_space F i.succ))
    let Y := remainder A d r s (F 0)
    by_cases hz : Y = 0
    · refine ⟨h, by omega, A, d, r, s, hd, hp, le_antisymm hA ?_⟩
      apply family_le _ _ _ he.ge
      refine mem_of_rem A d r s (F 0) hd le_rfl ?_
      change liftInt Y ∈ _
      simp [hz, show liftInt (0 : IntSquare k) = 0 from by ext; simp [liftInt]]
    obtain ⟨p, q, hy⟩ : ∃ p q : Fin k, Y p q ≠ 0 := by
      by_contra! hall
      exact hz (Matrix.ext hall)
    have hY : liftInt Y ∈ space F := rem_mem A d r s (F 0) hA (mem_space F 0)
    have hb := le_border A d Y p q hd hy
    refine ⟨h+1, Nat.succ_le_succ hh, border A d Y p q, d * Y p q,
      Fin.cons p r, Fin.cons q s, mul_ne_zero hd hy,
      border_signed A d r s Y p q hp (rem_vanish A d r s _ hp),
      le_antisymm (border_le A d Y p q hA hY) ?_⟩
    exact family_le _ _ (mem_of_rem A d r s _ hd hb (mem_border A d Y p q hd)) (he.ge.trans hb)

/-- Distinct pivot values certify linear independence over the reals. -/
theorem Pivots.linearIndependent {A : Fin h → Mat k k} (hp : Pivots A D) (hD : 0 < D) :
    LinearIndependent ℝ A := by
  refine Fintype.linearIndependent_iff.mpr fun w hw i => ?_
  obtain ⟨r, s, hrs⟩ := hp i
  have hz := congrArg (fun T : Mat k k => T r s) hw
  simpa [Matrix.sum_apply, hrs, hD.ne'] using hz

theorem Pivots.finrank {A : Fin h → Mat k k} (hp : Pivots A D) (hD : 0 < D) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range A)) = h := by
  rw [finrank_span_eq_card (hp.linearIndependent hD), Fintype.card_fin]

/-- An integer family admits an integer basis for its real span with a
common positive pivot and no increase in the number of equations. -/
theorem integer_basis (F : Equations k m) :
    ∃ h ≤ m, ∃ (A : Equations k h) (D : ℕ), 0 < D ∧ Pivots (realFamily A) D ∧
      Submodule.span ℝ (Set.range (realFamily A)) =
        Submodule.span ℝ (Set.range (realFamily F)) := by
  obtain ⟨h, hh, A, d, r, s, hd, hp, he⟩ := eliminate F
  let C : Equations k h := fun i => d • A i
  have hd2 : 0 < (d * d).toNat := by
    have := mul_self_pos.mpr hd
    omega
  have hc : (((d * d).toNat : ℕ) : ℝ) = (d : ℝ) * d := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg _), Int.cast_mul]
  refine ⟨h, hh, C, (d * d).toNat, hd2, ?_, ?_⟩
  · intro i
    refine ⟨r i, s i, fun j => ?_⟩
    change (((d • A j) (r i) (s i) : ℤ) : ℝ) = _
    rw [Matrix.smul_apply, hp i j, hc]
    split <;> simp
  · refine Eq.trans ?_ he
    apply le_antisymm
    · refine space_le C (space A) (fun i => ?_)
      rw [show C i = d • A i from rfl, lift_mul]
      exact (space A).smul_mem _ (mem_space _ _)
    · exact space_le A (space C) (fun i => divide_mem hd (mem_space C i))

/-- The pivot count is the dimension of the span of the original family. -/
theorem integer_basis_dimension (F : Equations k m) :
    let E := Submodule.span ℝ (Set.range (realFamily F))
    ∃ (A : Equations k (Module.finrank ℝ E)) (D : ℕ), 0 < D ∧
      Pivots (realFamily A) D ∧ Submodule.span ℝ (Set.range (realFamily A)) = E := by
  obtain ⟨h, _, A, D, hD, hp, he⟩ := integer_basis F
  have hr := hp.finrank hD
  rw [he] at hr
  dsimp only
  rw [hr]
  exact ⟨A, D, hD, hp, he⟩

private theorem clear_entries (T : Mat k k)
    (hT : ∀ i j, ∃ q : ℚ, T i j = (q : ℝ)) :
    ∃ (X : IntSquare k) (c : ℕ), 0 < c ∧ liftInt X = (c : ℝ) • T := by
  choose a ha using hT
  let c := ∏ i, ∏ j, (a i j).den
  have hc : 0 < c := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  have h (i j : Fin k) : ∃ m : ℤ, (m : ℝ) = (c : ℝ) * T i j := by
    have hd : (a i j).den ∣ c :=
      (Finset.dvd_prod_of_mem (fun l => (a i l).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun r => ∏ l, (a r l).den) (Finset.mem_univ i))
    obtain ⟨t, ht⟩ := hd
    refine ⟨(a i j).num * t, ?_⟩
    have he : (a i j : ℝ) * (a i j).den = (a i j).num := by
      exact_mod_cast Rat.mul_den_eq_num (a i j)
    rw [ht, ha, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← he]
    ring
  choose X hX using h
  exact ⟨Matrix.of X, c, hc, Matrix.ext fun i j => hX i j⟩

/-- The integral pivot basis for the rational space in Section 2.
Only entrywise rationality of the supplied generators is required. -/
theorem rational_basis (F : Fin m → Mat k k)
    (hF : ∀ a i j, ∃ q : ℚ, F a i j = (q : ℝ)) :
    ∃ h ≤ m, ∃ (A : Equations k h) (D : ℕ), 0 < D ∧ Pivots (realFamily A) D ∧
      Submodule.span ℝ (Set.range (realFamily A)) = Submodule.span ℝ (Set.range F) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range F)) = h := by
  choose X c hc hX using fun a => clear_entries (F a) (hF a)
  obtain ⟨h, hh, A, D, hd, hp, he⟩ := integer_basis X
  have he' : space X = Submodule.span ℝ (Set.range F) := by
    apply le_antisymm
    · refine space_le _ _ fun i => ?_
      rw [hX i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro T ⟨i, rfl⟩
      apply ((space X).smul_mem_iff (show (c i : ℝ) ≠ 0 by exact_mod_cast (hc i).ne')).mp
      rw [← hX i]
      exact mem_space X i
  refine ⟨h, hh, A, D, hd, hp, he.trans he', ?_⟩
  rw [← he.trans he']
  exact hp.finrank hd

end FiniteBorsuk.MatrixModel.Pivot
