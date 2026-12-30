import FiniteBorsuk.HeightShell
import PointCount.Centers

/-!
A packing of real balls over finitely many arithmetic prefixes.
Only the left lists need be disjoint. The radius in the integer
point count is 1.005 times the radius used to test the centers.
-/
noncomputable section
open Set Metric MeasureTheory Configuration PointCount
open ShadowVerification.Spherical
open scoped Classical

namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
variable {ι : Type} [Fintype ι]

def goodFraction (G : ι → Set Space) : ℝ :=
  (∑ i, volume.real (G i)) / ((Fintype.card ι : ℝ) * V)

theorem kept_mass [Nonempty ι] (G : ι → Set Space)
    (cap : ∀ A : Set Direction, MeasurableSet A → Avoids A A →
      area (volume : Measure Space) A ≤ alpha)
    (hc : ∀ i, IsCompact (G i)) (hs : ∀ i, G i ⊆ shell)
    (many : alpha + 2 / 10000000 < goodFraction G) :
    (2 / 10000000) * ((Fintype.card ι : ℝ) * V) ≤
      ∑ i, volume.real (kept (G i)) := by
  have part (i : ι) :
      volume.real (G i) ≤ volume.real (kept (G i)) + alpha * V := by
    have sub : kept (G i) ⊆ G i := fun _ hx => hx.1
    have h := measureReal_inter_add_sdiff (μ := volume)
      (compact_kept (hc i)).measurableSet (hc i).measure_ne_top
    rw [inter_eq_self_of_subset_right sub] at h
    exact h.ge.trans (add_le_add le_rfl (discarded_volume cap (hc i) (hs i)))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => part i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hv := V_pos
  rw [goodFraction, lt_div_iff₀ (by positivity)] at many
  linarith

/-- One covering ball is in a single prefix. -/
private def patch {B : Type} (tag : B → ι) (z : B → Space)
    (a : ℕ) (b : B) (i : ι) : Set Space :=
  if tag b = i then closedBall (z b) (3 / (a:ℝ)) else ∅

omit [Fintype ι] in
private theorem patch_compact {B : Type} (tag : B → ι) (z : B → Space)
    (a : ℕ) (b : B) (i : ι) : IsCompact (patch tag z a b i) := by
  unfold patch
  split
  · exact isCompact_closedBall _ _
  · exact isCompact_empty

private theorem cover_estimate {B : Type} (tag : B → ι) (z : B → Space)
    {a : ℕ} (ha : 0 < a) (s : List B) (F : ι → Set Space)
    (sub : ∀ i x, x ∈ F i → ∃ b ∈ s, tag b = i ∧ dist x (z b) ≤ 3 / (a:ℝ)) :
    3 * (a:ℝ)^9 * (∑ i, volume.real (F i)) ≤ 4 * 3^9 * V * (s.length : ℝ) := by
  induction s generalizing F with
  | nil =>
    have empty (i : ι) : F i = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨b,hb,_⟩ := sub i x hx
      simp at hb
    simp [empty]
  | cons b s ih =>
    let P := patch tag z a b
    let D := fun i => F i \ P i
    have rem (i : ι) (x : Space) (hx : x ∈ D i) :
        ∃ c ∈ s, tag c = i ∧ dist x (z c) ≤ 3 / (a:ℝ) := by
      obtain ⟨c,hc,he,hd⟩ := sub i x hx.1
      rcases List.mem_cons.mp hc with eq | mem
      · subst c
        exact (hx.2 (by simpa [P,patch,he,mem_closedBall] using hd)).elim
      · exact ⟨c,mem,he,hd⟩
    have add (i : ι) : volume.real (F i) ≤ volume.real (P i) + volume.real (D i) := by
      by_cases htop : volume (F i) = ⊤
      · rw [Measure.real, htop, ENNReal.toReal_top]
        exact add_nonneg measureReal_nonneg measureReal_nonneg
      have hs := measureReal_inter_add_sdiff (μ := volume)
        (patch_compact tag z a b i).measurableSet htop
      rw [← hs]
      exact add_le_add
        (measureReal_mono inter_subset_right (patch_compact tag z a b i).measure_ne_top) le_rfl
    have one : (∑ i, volume.real (P i)) = volume.real (closedBall (z b) (3 / (a:ℝ))) := by
      rw [Finset.sum_eq_single (tag b)]
      · simp [P,patch]
      · intro i _ h
        simp [P,patch,Ne.symm h]
      · simp
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => add i)
    rw [Finset.sum_add_distrib, one] at bound
    refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 3 * (a:ℝ)^9)).trans ?_
    rw [mul_add, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm]
    exact add_le_add (ih D rem) (ball_ratio _ ha)

/-- A representative is selected by its prefix, trimming rule and
membership in the enlarged ball. -/
def localList (C : List Vector9) (tagOf : Vector9 → ι) (trim : Vector9 → Bool)
    (position : Vector9 → Space) (a : ℕ) (i : ι) (x : Space) : List Vector9 :=
  C.filter fun p => trim p && decide (tagOf p = i ∧ dist x (position p) ≤ 1.005 / (a:ℝ))

omit [Fintype ι] in
theorem local_overlap {C : List Vector9} {tagOf : Vector9 → ι} {trim : Vector9 → Bool}
    {position : Vector9 → Space} {a : ℕ} (ha : 0 < a) {i j : ι} {x y : Space} {p : Vector9}
    (hx : p ∈ localList C tagOf trim position a i x)
    (hy : p ∈ localList C tagOf trim position a j y) :
    j = i ∧ dist x y ≤ 3 / (a:ℝ) := by
  simp only [localList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  refine ⟨hy.2.2.1.symm.trans hx.2.2.1, (dist_triangle x (position p) y).trans ?_⟩
  rw [dist_comm (position p)]
  refine (add_le_add hx.2.2.2 hy.2.2.2).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The local count for each equal-radius pair suffices to supply all the
volume and overlap requirements of the finite packing argument. -/
theorem partnered_of_local [Nonempty ι] (G : ι → Set Space)
    (cap : ∀ A : Set Direction, MeasurableSet A → Avoids A A →
      area (volume : Measure Space) A ≤ alpha)
    (hc : ∀ i, IsCompact (G i)) (hs : ∀ i, G i ⊆ shell)
    (many : alpha + 2 / 10000000 < goodFraction G)
    {C : List Vector9} {M N D R a : ℕ} (ha : 0 < a) (card : Fintype.card ι = R^7)
    (tagOf : Vector9 → ι) (trim : Vector9 → Bool) (position : Vector9 → Space)
    (counts : ∀ i x, x ∈ G i → ∀ y, y ∈ G i → ‖x‖ = ‖y‖ → inner ℝ x y = 0 →
      LocalCount.Inputs ℝ M R a N D (rectangle (Records.orth id)
        (localList C tagOf trim position a i x) (localList C tagOf trim position a i y))) :
    Centers.Partnered ℝ C M N D R a := by
  let B := Σ i, ↥(kept (G i))
  let L := fun b : B => localList C tagOf trim position a b.1 b.2.val
  have pair (b : B) : ∃ y ∈ G b.1, ‖b.2.val‖ = ‖y‖ ∧ inner ℝ b.2.val y = 0 := b.2.prop.2
  choose partner hmem hn ho using pair
  let T := fun b : B => localList C tagOf trim position a b.1 (partner b)
  refine ⟨B,L,T,3 * (a:ℝ)^9 * (∑ i, volume.real (kept (G i))) / V,
    fun _ => ⟨List.filter_sublist,List.filter_sublist⟩, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ V_pos]
    have h := kept_mass G cap hc hs many
    rw [card, Nat.cast_pow] at h
    push_cast
    calc
      _ = 3 * (a:ℝ)^9 * (2 / 10000000 * ((R:ℝ)^7 * V)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · intro s hit
    rw [div_le_iff₀ V_pos]
    have cover (i : ι) (x : Space) (hx : x ∈ kept (G i)) :
        ∃ b ∈ s, b.1 = i ∧ dist x b.2.val ≤ 3 / (a:ℝ) := by
      obtain ⟨b,hb,p,hl,hr⟩ := hit ⟨i,x,hx⟩
      exact ⟨b,hb,local_overlap ha hl hr⟩
    exact (cover_estimate (fun b : B => b.1) (fun b => b.2.val) ha s
      (fun i => kept (G i)) cover).trans_eq (by ring)
  · intro b
    exact counts b.1 b.2.val b.2.prop.1 (partner b) (hmem b) (hn b) (ho b)

end FiniteBorsuk.Height
