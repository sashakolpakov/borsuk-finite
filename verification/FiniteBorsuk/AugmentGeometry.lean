module

public import Reduction
public import Mathlib.Tactic.LinearCombination

/-!
# Adding k points at the diameter

Starting with a spherical family of squared radius r ≤ 1 and diameter √2,
append k points in k new coordinates with Gram matrix I + (1-r) J.
This forces k additional colors, even if the original list had repetitions.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Augment

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A finite Euclidean set of diameter √2 admitting no cover by m pieces
of smaller diameter. Hence at least m+1 pieces are necessary. -/
def Obstruction (d m : ℕ) : Prop :=
  ∃ S : Set (E d), S.Finite ∧ Metric.diam S = Real.sqrt 2 ∧
    ¬ ∃ P : Fin m → Set (E d), (⋃ a, P a) = S ∧ ∀ a, Metric.diam (P a) < Metric.diam S

variable {d k m : ℕ} {ι : Type*}

def Forces (p : ι → E d) (m : ℕ) : Prop :=
  ∀ c : ι → Fin m, ∃ i j, c i = c j ∧ dist (p i) (p j) = Real.sqrt 2

theorem obstruction [Fintype ι] (p : ι → E d) (hm : 0 < m)
    (hbound : ∀ i j, dist (p i) (p j) ≤ Real.sqrt 2) (h : Forces p m) :
    Obstruction d m := by
  have fin : (Set.range p).Finite := Set.finite_range p
  have diameter : Metric.diam (Set.range p) = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hbound i j
    · obtain ⟨i,j,_,hd⟩ := h (fun _ => ⟨0, hm⟩)
      rw [← hd]
      exact Metric.dist_le_diam_of_mem fin.isBounded (Set.mem_range_self i) (Set.mem_range_self j)
  refine ⟨Set.range p, fin, diameter, ?_⟩
  rintro ⟨P,hP,hsmall⟩
  have covers (i : ι) : ∃ a, p i ∈ P a := by
    rw [← Set.mem_iUnion,hP]
    exact Set.mem_range_self i
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice covers
  obtain ⟨i,j,he,hd⟩ := h c
  have sub : P (c j) ⊆ Set.range p := by
    rw [← hP]
    exact Set.subset_iUnion P (c j)
  have hi : p i ∈ P (c j) := he ▸ hc i
  have lower := Metric.dist_le_diam_of_mem (fin.subset sub).isBounded hi (hc j)
  rw [hd, ← diameter] at lower
  exact (hsmall (c j)).not_ge lower

def join (x : E d) (y : E k) : E (d+k) := WithLp.toLp 2 (Fin.append x y)

lemma join_dist_sq (x y : E d) (u v : E k) :
    dist (join x u) (join y v)^2 = dist x y ^ 2 + dist u v ^ 2 := by
  simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    Fin.sum_univ_add, join, Fin.append_left, Fin.append_right]

lemma join_dist (x y : E d) (u : E k) :
    dist (join x u) (join y u) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [join_dist_sq,dist_self]
  simp

/-- The shift c solves k c² + 2 c = 1-r, also when k=0. -/
lemma shift_exists (k : ℕ) {r : ℝ} (hr : r ≤ 1) :
    ∃ c : ℝ, (k : ℝ)*c^2+2*c = 1-r := by
  let a := 1-r
  have ha : 0 ≤ a := sub_nonneg.mpr hr
  let s := Real.sqrt (1+k*a)
  have hs : s^2 = 1+k*a := Real.sq_sqrt (by positivity)
  have hpos : 0 < s+1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  refine ⟨a/(s+1),?_⟩
  change (k : ℝ)*(a/(s+1))^2+2*(a/(s+1)) = a
  field_simp
  linear_combination -a * hs

def extra (c : ℝ) (i : Fin k) : E k :=
  WithLp.toLp 2 fun j => (if i=j then 1 else 0) + c

lemma extra_norm_sq (i : Fin k) (c : ℝ) :
    ‖extra c i‖^2 = (k : ℝ)*c^2 + 2*c + 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j : Fin k, (c^2 + if i=j then 2*c+1 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [extra, PiLp.toLp_apply]
      split <;> ring
    _ = _ := by simp [Finset.sum_add_distrib, add_assoc]

lemma extra_dist_sq {i j : Fin k} (c : ℝ) (hij : i ≠ j) :
    dist (extra c i) (extra c j)^2 = 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ l : Fin k, ((if i=l then (1:ℝ) else 0) + if j=l then 1 else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [extra, PiLp.sub_apply]
      by_cases hil : i=l
      · subst l
        simp [hij.symm]
      split_ifs <;> ring
    _ = _ := by norm_num [Finset.sum_add_distrib]

def enlarged (p : ι → E d) (c : ℝ) : ι ⊕ Fin k → E (d+k)
  | .inl i => join (p i) 0
  | .inr j => join 0 (extra c j)

lemma old_dist (p : ι → E d) (c : ℝ) (i j : ι) :
    dist (enlarged (k := k) p c (.inl i)) (enlarged p c (.inl j)) =
      dist (p i) (p j) := join_dist _ _ _

lemma new_dist (p : ι → E d) (c : ℝ) {i j : Fin k} (hij : i ≠ j) :
    dist (enlarged p c (.inr i)) (enlarged p c (.inr j)) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [enlarged, enlarged, join_dist_sq, extra_dist_sq c hij, dist_self,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma mixed_dist (p : ι → E d) (c r : ℝ) (hc : (k : ℝ)*c^2+2*c = 1-r)
    (hr : ∀ i, ‖p i‖^2 = r) (i : ι) (j : Fin k) :
    dist (enlarged p c (.inl i)) (enlarged p c (.inr j)) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [enlarged, enlarged, join_dist_sq, dist_zero_right, dist_zero_left, hr,
    extra_norm_sq, hc, Real.sq_sqrt (by norm_num)]
  ring

/-- A successful coloring must use k distinct colors on the new points
and avoid all of those colors on the original list. -/
theorem forces_enlarged (p : ι → E d) (c r : ℝ) (hc : (k : ℝ)*c^2+2*c = 1-r)
    (hr : ∀ i, ‖p i‖^2 = r) (h : Forces p m) : Forces (enlarged (k := k) p c) (m+k) := by
  classical
  intro color
  by_contra hn
  let newColor (j : Fin k) := color (.inr j)
  have hi : Function.Injective newColor := by
    intro i j he
    by_contra hne
    exact hn ⟨.inr i,.inr j,he,new_dist p c hne⟩
  let used := Finset.univ.image newColor
  have hcard : Fintype.card ↥(usedᶜ : Finset (Fin (m+k))) = m := by
    rw [Fintype.card_coe,Finset.card_compl]
    simp [used,Finset.card_image_of_injective _ hi]
  let e := Fintype.equivFinOfCardEq hcard
  have ho (i : ι) : color (.inl i) ∈ (usedᶜ : Finset (Fin (m+k))) := by
    rw [Finset.mem_compl]
    intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    exact hn ⟨.inl i,.inr j,hj.symm,mixed_dist p c r hc hr i j⟩
  obtain ⟨i,j,he,hd⟩ := h (fun i => e ⟨color (.inl i),ho i⟩)
  exact hn ⟨.inl i,.inl j,congrArg Subtype.val (e.injective he),
    (old_dist p c i j).trans hd⟩

theorem augment [Fintype ι] (k : ℕ) (p : ι → E d) (hm : 0 < m)
    (r : ℝ) (hr : r ≤ 1) (hs : ∀ i, ‖p i‖^2 = r)
    (hb : ∀ i j, dist (p i) (p j) ≤ Real.sqrt 2) (h : Forces p m) :
    Obstruction (d+k) (m+k) := by
  obtain ⟨c,hc⟩ := shift_exists k hr
  refine obstruction (enlarged p c) (by omega) ?_ (forces_enlarged p c r hc hs h)
  rintro (i|i) (j|j)
  · rw [old_dist]
    exact hb i j
  · exact (mixed_dist p c r hc hs i j).le
  · rw [dist_comm]
    exact (mixed_dist p c r hc hs j i).le
  · by_cases hij : i=j
    · subst j
      rw [dist_self]
      exact Real.sqrt_nonneg _
    exact (new_dist p c hij).le

end FiniteBorsuk.Augment
