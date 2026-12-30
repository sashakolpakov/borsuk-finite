import FiniteBorsuk.WeightedGeometry

/-! Section 10. We draw uniformly in the unit ball and subtract the
common threshold times the squared norm from every score. This preserves
all comparisons with the corresponding spherical draw away from zero.
The expectations use unnormalized volume, so the final inequality has
the same positive volume factor on both sides. -/

noncomputable section

open Module Submodule MeasureTheory Set Metric
open scoped RealInnerProductSpace Classical ENNReal

namespace PointCount.Weighted.Geometry

open Slice

variable {α : Type} (X V : α → Space)

def score (g : Space) : Draw α ℝ where
  x i := ⟪X i,g⟫^2 - threshold * ‖g‖^2
  p i := (‖g‖^2 - ⟪X i,g⟫^2 - ⟪V i,g⟫^2) - threshold * ‖g‖^2

def inside (i j : α) : Prop := cut X i (V i) j

private theorem projection {x y v : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hv : ‖v‖ = 1) (hxy : ⟪x,y⟫ = 0) (hxv : ⟪x,v⟫ = 0) (hvy : ⟪v,y⟫ = 0)
    (g : Space) :
    ⟪y,g⟫^2 ≤ ‖g‖^2 - ⟪x,g⟫^2 - ⟪v,g⟫^2 := by
  have h := real_inner_self_nonneg
    (x := g - ⟪x,g⟫ • x - ⟪y,g⟫ • y - ⟪v,g⟫ • v)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x g, real_inner_comm y g,
    real_inner_comm v g, real_inner_comm x y, real_inner_comm x v,
    real_inner_comm v y, hxy, hxv, hvy, norm_smul, Real.norm_eq_abs, hx, hy, hv, mul_one, sq_abs] at h
  linarith

private theorem line_null {x : Space} (hx : ⟪x,x⟫ ≠ 0) :
    ∀ᵐ g ∂volume, ⟪x,g⟫ ≠ 0 := by
  have hp : (ℝ ∙ x)ᗮ ≠ ⊤ := by
    intro he
    have hm : x ∈ (ℝ ∙ x)ᗮ := by rw [he]; trivial
    exact hx (mem_orthogonal_singleton_iff_inner_right.mp hm)
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hp)
  intro g hg
  exact mem_orthogonal_singleton_iff_inner_right.mpr (not_not.mp hg)

private theorem strict_ae {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x,y⟫ = 0) : ∀ᵐ g ∂volume, ⟪x,g⟫^2 ≠ ⟪y,g⟫^2 := by
  have hd : ⟪x-y,x-y⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, hx,hy,hxy]; norm_num
  have hs : ⟪x+y,x+y⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, hx,hy,hxy]; norm_num
  filter_upwards [line_null hd, line_null hs] with g h1 h2
  rw [inner_sub_left] at h1
  rw [inner_add_left] at h2
  intro he
  exact mul_ne_zero h1 h2 (by linarith)

variable {X V}

theorem admissible_ae [Fintype α] (u : List α)
    (hu : ∀ i, ‖X i‖ = 1) (hv : ∀ i, ‖V i‖ = 1) (ho : ∀ i, ⟪X i,V i⟫ = 0) :
    ∀ᵐ g ∂volume, Admissible u (perp X) (inside X V) (score X V g) := by
  have h : ∀ᵐ g ∂volume, ∀ i j, perp X i j → ⟪X i,g⟫^2 ≠ ⟪X j,g⟫^2 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases he : perp X i j
    · exact (strict_ae (hu i) (hu j) he).mono fun _ ht _ => ht
    · exact ae_of_all _ fun _ h => False.elim (he h)
  filter_upwards [h] with g hg
  constructor
  · intro i _ j _ he
    exact fun eq => hg i j he (sub_left_inj.mp eq)
  · intro i _ j _ he
    exact sub_le_sub_right (projection (hu i) (hu j) (hv i) he.1 (ho i) he.2 g) _

def law : Measure Space := volume.restrict (ball 0 1)

instance : IsFiniteMeasure law where
  measure_univ_lt_top := by rw [law, Measure.restrict_apply_univ]; exact measure_ball_lt_top

theorem law_size : law.real univ = V₉ := by
  rw [law,measureReal_restrict_apply_univ,ball9 finrank_euclideanSpace_fin]

theorem measurable_good (X V : α → Space) (i : α) :
    MeasurableSet {g | good 0 (score X V g) i} := by
  unfold good pass score
  refine meas_and (measurableSet_lt ?_ ?_) (measurableSet_le ?_ ?_) <;> fun_prop

theorem law_good {i : α} (hx : ‖X i‖ = 1) (hy : ‖V i‖ = 1) (ho : ⟪X i,V i⟫ = 0) :
    V₉ * (cap-reject) ≤ law.real {g | good 0 (score X V g) i} := by
  let M := miss (X i)
  let R := region (X i) (V i) discarded
  let G := {g | good 0 (score X V g) i}
  have hc : Gᶜ ∩ ball 0 1 ⊆ M ∪ R := by
    rintro g ⟨hf,hg⟩
    rw [mem_ball, dist_zero_right] at hg
    change ¬good 0 (score X V g) i at hf
    by_cases ht : threshold * ‖g‖^2 < ⟪X i,g⟫^2
    · right
      refine ⟨hg,ht,?_⟩
      unfold discarded
      by_contra! h
      exact hf ⟨sub_pos.mpr ht, sub_le_sub_right (by linarith) _⟩
    · exact Or.inl ⟨hg,not_lt.mp ht⟩
  have hfin : volume (M ∪ R) ≠ ∞ := by
    apply measure_ne_top_of_subset _ (measure_ball_lt_top (x := (0:Space)) (r := 1)).ne
    intro g hg
    rw [mem_ball, dist_zero_right]
    exact hg.elim (fun hm => hm.1) (fun hr => hr.1)
  have hle : law.real Gᶜ ≤ V₉*(1-cap) + V₉*reject := by
    rw [law,measureReal_restrict_apply' measurableSet_ball]
    exact (measureReal_mono hc hfin).trans ((measureReal_union_le M R).trans
      (add_le_add (miss_bound finrank_euclideanSpace_fin hx)
        (reject_bound finrank_euclideanSpace_fin hx hy ho)))
  rw [measureReal_compl (show MeasurableSet G from measurable_good X V i), law_size] at hle
  change _ ≤ law.real G
  linarith only [hle]

theorem measurable_wins (X V : α → Space) (i j : α) :
    MeasurableSet {g | wins 0 (score X V g) i j} := by
  unfold wins pass score
  refine meas_and (measurableSet_lt ?_ ?_)
    (meas_and (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_)) <;> fun_prop

theorem law_wins (V : α → Space) {i j : α}
    (hx : ‖X i‖ = 1) (hy : ‖X j‖ = 1) (ho : perp X i j) :
    law.real {g | wins 0 (score X V g) i j} ≤ V₉ * joint := by
  rw [law, measureReal_restrict_apply' measurableSet_ball]
  refine le_trans (measureReal_mono ?_ ?_) (joint_bound finrank_euclideanSpace_fin hx hy ho)
  · rintro g ⟨⟨hi,_,h⟩,hg⟩
    rw [mem_ball, dist_zero_right] at hg
    exact ⟨hg, sub_pos.mp hi, (sub_lt_sub_iff_right _).mp h⟩
  · apply measure_ne_top_of_subset _ (measure_ball_lt_top (x := (0:Space)) (r := 1)).ne
    intro g hg
    simpa only [mem_ball,dist_zero_right] using hg.1

private theorem indicator_int (p : Space → Prop) (hp : MeasurableSet {g | p g}) (a : ℝ) :
    Integrable (fun g => if p g then a else 0) law ∧
    (∫ g, if p g then a else 0 ∂law) = law.real {g | p g} * a := by
  have eq : (fun g => if p g then a else 0) = {g | p g}.indicator (fun _ => a) := by
    ext g
    simp [Set.indicator]
  rw [eq]
  exact ⟨(integrable_const _).indicator hp, integral_indicator_const _ hp⟩

private theorem total_cons (i : α) (u : List α) (w : α → ℝ) :
    total (i :: u) w = w i + total u w := by
  rw [total,List.map_cons,List.sum_cons]
  rfl

private theorem upper_total (u : List α) (w : α → ℝ) (f : α → Space → ℝ) (a : ℝ)
    (h : ∀ i ∈ u, Integrable (f i) law ∧ (∫ g, f i g ∂law) ≤ a*w i) :
    Integrable (fun g => total u (fun i => f i g)) law ∧
    (∫ g, total u (fun i => f i g) ∂law) ≤ a*total u w := by
  induction u with
  | nil => simp [total]
  | cons i u ih =>
    obtain ⟨hi,hi'⟩ := h i (by simp)
    obtain ⟨hj,hj'⟩ := ih (fun j h' => h j (List.mem_cons_of_mem i h'))
    simp only [total_cons]
    refine ⟨hi.add hj,?_⟩
    rw [integral_add hi hj, mul_add]
    exact add_le_add hi' hj'

private theorem lower_total (u : List α) (w : α → ℝ) (f : α → Space → ℝ) (a : ℝ)
    (h : ∀ i ∈ u, Integrable (f i) law ∧ a*w i ≤ ∫ g, f i g ∂law) :
    Integrable (fun g => total u (fun i => f i g)) law ∧
    a*total u w ≤ ∫ g, total u (fun i => f i g) ∂law := by
  induction u with
  | nil => simp [total]
  | cons i u ih =>
    obtain ⟨hi,hi'⟩ := h i (by simp)
    obtain ⟨hj,hj'⟩ := ih (fun j h' => h j (List.mem_cons_of_mem i h'))
    simp only [total_cons]
    refine ⟨hi.add hj,?_⟩
    rw [integral_add hi hj, mul_add]
    exact add_le_add hi' hj'

variable {u : List α} {w : α → ℝ}

theorem total_score (wn : ∀ i ∈ u, 0 ≤ w i)
    (hu : ∀ i, ‖X i‖ = 1) (hv : ∀ i, ‖V i‖ = 1) (ho : ∀ i, ⟪X i,V i⟫ = 0) :
    Integrable (fun g => mass u w (good 0 (score X V g))) law ∧
    V₉*(cap-reject)*total u w ≤ ∫ g, mass u w (good 0 (score X V g)) ∂law := by
  refine lower_total u w (fun i g => if good 0 (score X V g) i then w i else 0)
    (V₉*(cap-reject)) ?_
  intro i hi
  obtain ⟨hi₀,hint⟩ := indicator_int _ (measurable_good X V i) (w i)
  exact ⟨hi₀,hint.symm ▸ mul_le_mul_of_nonneg_right (law_good (hu i) (hv i) (ho i)) (wn i hi)⟩

def penalty (u : List α) (X V : α → Space) (w : α → ℝ) (g : Space) : ℝ :=
  total u (fun i => total u (charge (perp X) (inside X V) w 0 (score X V g) i))

def uncovered (u : List α) (X V : α → Space) (w : α → ℝ) (i : α) : ℝ :=
  mass u w (outside (perp X) (inside X V) i)

theorem total_penalty (V : α → Space) (wn : ∀ i ∈ u, 0 ≤ w i) (hu : ∀ i, ‖X i‖ = 1) :
    Integrable (penalty u X V w) law ∧
    (∫ g, penalty u X V w g ∂law) ≤ V₉ * joint * total u (uncovered u X V w) := by
  refine upper_total u (uncovered u X V w) (fun i g =>
    total u (charge (perp X) (inside X V) w 0 (score X V g) i)) (V₉ * joint) ?_
  intro i _
  refine upper_total u (fun j => if outside (perp X) (inside X V) i j then w j else 0)
    (fun j g => charge (perp X) (inside X V) w 0 (score X V g) i j) (V₉ * joint) ?_
  intro j hj
  by_cases he : outside (perp X) (inside X V) i j
  · simp only [charge,he,true_and,ite_true]
    obtain ⟨h₀,hint⟩ := indicator_int _ (measurable_wins X V i j) (w j)
    refine ⟨h₀,?_⟩
    rw [hint]
    exact mul_le_mul_of_nonneg_right (law_wins V (hu i) (hu j) he.1) (wn j hj)
  · simp [charge,he]

/-- The weighted perpendicularity theorem for any list of distinct
lines given by unit representatives in dimension nine. -/
theorem size [Fintype α] (hu : ∀ i, ‖X i‖ = 1)
    (distinct : Function.Injective (fun i => ℝ ∙ X i))
    (nd : u.Nodup) (wn : ∀ i ∈ u, 0 ≤ w i) (unit : total u w = 1)
    (small : ∀ s : List α, s.Sublist u → Free (perp X) s → total s w ≤ 1/45) :
    62000000000000 < u.length := by
  apply Nat.lt_of_not_ge
  intro hn
  obtain ⟨V,hv,ho,geom⟩ := flat_data u w hu distinct
  have nonneg (i : α) (_ : i ∈ u) : 0 ≤ uncovered u X V w i := by
    unfold uncovered mass total
    apply List.sum_nonneg
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    split
    · exact wn j hj
    · exact le_rfl
  have hsum : total u (uncovered u X V w) ≤ 1170423798141 :=
    WeightedBounds.sum_bound (h := uncovered u X V w) hn (basis_bound nd wn unit nonneg (geom.draws wn))
  obtain ⟨il,lb⟩ := total_score wn hu hv ho
  obtain ⟨ir,ub⟩ := total_penalty V wn hu
  have h : ∀ᵐ g ∂law, mass u w (good 0 (score X V g)) ≤ 1/45 + penalty u X V w g := by
    filter_upwards [ae_restrict_of_ae (admissible_ae u hu hv ho)] with g ok
    exact (survivor_cost wn (perp_symm X) ok).trans
      (add_le_add_left (small _ List.filter_sublist (survivors_free (perp_symm X) ok)) _)
  have h' := integral_mono_ae il ((integrable_const _).add ir) h
  simp only [Pi.add_apply] at h'
  rw [integral_add (integrable_const (1/45:ℝ)) ir,integral_const,law_size,smul_eq_mul] at h'
  rw [unit,mul_one] at lb
  have hp := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg V₉_pos.le (show 0 ≤ joint by norm_num [joint]))
  have gap : 1/45 + joint*1170423798141 < cap-reject := by
    norm_num [joint,cap,reject]
  exact (not_le.mpr (mul_lt_mul_of_pos_left gap V₉_pos)) (by linarith only [h',lb,ub,hp])

/-- Section 10, in the form for weighted lines indexed by a finite type.
Choose any unit representative of each line. -/
theorem weighted_bound [Fintype α] (hu : ∀ i, ‖X i‖ = 1)
    (distinct : Function.Injective (fun i => ℝ ∙ X i))
    (wn : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1)
    (small : ∀ s : Finset α, (∀ i ∈ s, ∀ j ∈ s, ⟪X i, X j⟫ ≠ 0) →
      ∑ i ∈ s, w i < 1/45) :
    62000000000000 < Fintype.card α := by
  let u := (Finset.univ : Finset α).toList
  have nd : u.Nodup := Finset.nodup_toList _
  have hu' : total u w = 1 := by
    rw [total, ← List.sum_toFinset w nd]
    simpa only [u, Finset.toList_toFinset] using unit
  have h := size hu distinct nd (fun i _ => wn i) hu' (by
    intro s hs hf
    rw [total, ← List.sum_toFinset w (nd.sublist hs)]
    exact (small s.toFinset (fun i hi j hj =>
      hf i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj))).le)
  simpa [u] using h

end PointCount.Weighted.Geometry
