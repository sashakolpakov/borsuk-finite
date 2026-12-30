module

public import FiniteBorsuk.WeightedIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Section 10. Orthogonal slices of subsets of the real unit ball. -/

@[expose] public noncomputable section

open MeasureTheory Module Submodule Set Metric Real
open scoped RealInnerProductSpace ENNReal

namespace PointCount.Weighted.Slice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Rest (x : E) := ↥((ℝ ∙ x)ᗮ)

def point (x : E) (a : ℝ) (v : Rest x) : E := a • x + (v : E)

variable {x : E}

theorem rest_dim [FiniteDimensional ℝ E] (hx : ‖x‖ = 1) {d : ℕ} (hd : finrank ℝ E = d+1) :
    finrank ℝ (Rest x) = d := by
  have : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton this, hd, add_comm]

theorem coord (hx : ‖x‖ = 1) (a : ℝ) (v : Rest x) :
    ⟪x, point x a v⟫ = a := by
  have h : ⟪x,(v : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp [point, inner_add_right, real_inner_smul_right, hx, h]

theorem length_sq (hx : ‖x‖ = 1) (a : ℝ) (v : Rest x) :
    ‖point x a v‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
  have h : ⟪x,(v : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp [point, norm_add_sq_real, norm_smul, hx, real_inner_smul_left, h]

theorem coord_rest (y : Rest x) (a : ℝ) (v : Rest x) :
    ⟪(y : E), point x a v⟫ = ⟪y, v⟫ := by
  have h : ⟪(y : E),x⟫ = 0 := mem_orthogonal_singleton_iff_inner_left.mp y.property
  rw [point, inner_add_right, real_inner_smul_right, h, mul_zero, zero_add]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem preserving (hx : ‖x‖ = 1) :
    MeasurePreserving (fun p : ℝ × Rest x => point x p.1 p.2)
      (volume.prod volume) volume := by
  let e : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ x) := {
    toLinearEquiv := LinearEquiv.toSpanNonzeroSingleton ℝ E x
      (norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero))
    norm_map' := fun t => by
      change ‖t • x‖ = ‖t‖
      rw [norm_smul, hx, mul_one] }
  have hp := (ℝ ∙ x).orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp (ℝ ∙ x) (Rest x)).comp
      (e.measurePreserving.prod (MeasurePreserving.id (volume : Measure (Rest x)))))
  exact hp

def fiber (x : E) (S : Set E) (a : ℝ) : Set (Rest x) :=
  point x a ⁻¹' S

theorem fubini (hx : ‖x‖ = 1) {S : Set E} (hm : MeasurableSet S)
    (hf : volume S ≠ ∞) :
    Integrable (fun a => volume.real (fiber x S a)) ∧
      volume.real S = ∫ a, volume.real (fiber x S a) := by
  let T := (fun p : ℝ × Rest x => point x p.1 p.2) ⁻¹' S
  have ht : MeasurableSet T := hm.preimage (preserving hx).measurable
  have he : (volume.prod volume) T = volume S :=
    (preserving hx).measure_preimage hm.nullMeasurableSet
  have hfin : (volume.prod volume) T ≠ ∞ := he ▸ hf
  refine ⟨Measure.integrable_measure_prodMk_left ht hfin, ?_⟩
  rw [measureReal_def, ← he, Measure.prod_apply ht,
    ← integral_toReal (measurable_measure_prodMk_left ht).aemeasurable (Measure.ae_measure_lt_top ht hfin)]
  rfl

/-- Slice over both signs of the scalar coordinate. The bound on a slice
can be given as an ordinary function of its absolute value. -/
theorem bound (hx : ‖x‖ = 1) {S : Set E} (hm : MeasurableSet S)
    (hf : volume S ≠ ∞) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hs : ∀ a, (fiber x S a).Nonempty → |a| ∈ Icc l u)
    (hb : ∀ a, |a| ∈ Icc l u → volume.real (fiber x S a) ≤ w |a|) :
    volume.real S ≤ 2 * ∫ a in l..u, w a := by
  obtain ⟨hi,he⟩ := fubini hx hm hf
  let f := fun a : ℝ => volume.real (fiber x S a)
  have hd : AEDisjoint volume (Icc (-u) (-l)) (Icc l u) := by
    apply measure_mono_null _ (measure_singleton (0:ℝ))
    rintro a ⟨⟨_,h⟩,⟨h',_⟩⟩
    exact mem_singleton_iff.mpr (by linarith)
  have hz : ∀ a ∉ Icc (-u) (-l) ∪ Icc l u, f a = 0 := by
    intro a ha
    have he' : fiber x S a = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hn
      have ha' := hs a hn
      apply ha
      rcases le_total 0 a with h | h
      · right
        simpa only [abs_of_nonneg h] using ha'
      · left
        rw [abs_of_nonpos h] at ha'
        exact ⟨neg_le.mp ha'.2, le_neg.mp ha'.1⟩
    simp [f,he']
  have hp : ∫ a in Icc l u, f a ≤ ∫ a in Icc l u, w a := by
    apply setIntegral_mono_on hi.integrableOn hw.integrableOn_Icc measurableSet_Icc
    intro a ha
    simpa only [abs_of_nonneg (hl.trans ha.1)] using
      hb a (by rwa [abs_of_nonneg (hl.trans ha.1)])
  have hn : ∫ a in Icc (-u) (-l), f a ≤ ∫ a in Icc (-u) (-l), w (-a) := by
    apply setIntegral_mono_on hi.integrableOn (hw.comp continuous_neg).integrableOn_Icc
      measurableSet_Icc
    intro a ha
    have ha' : |a| ∈ Icc l u := by
      rw [abs_of_nonpos (by linarith [ha.2])]
      exact ⟨le_neg.mpr ha.2, neg_le.mpr ha.1⟩
    have hba := hb a ha'
    rw [abs_of_nonpos (show a ≤ 0 by linarith [ha.2])] at hba
    exact hba
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_union₀ hd measurableSet_Icc.nullMeasurableSet hi.integrableOn hi.integrableOn]
  refine (add_le_add hn hp).trans (le_of_eq ?_)
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_neg hu), ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_comp_neg, neg_neg, neg_neg, two_mul]

end PointCount.Weighted.Slice
end

/-! Ball and annulus volume estimates for Section 10’s three events. -/

@[expose] public noncomputable section

open MeasureTheory Module Submodule Set Metric Real
open scoped RealInnerProductSpace ENNReal

namespace PointCount.Weighted.Slice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ball7 (hd : finrank ℝ E = 7) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0:E) r) = V₇ * r^7 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 3) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  rw [show Nat.doubleFactorial 7 = 105 by decide, ENNReal.toReal_ofReal (by positivity)]
  norm_num [V₇]
  ring

theorem ball8 (hd : finrank ℝ E = 8) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0:E) r) = V₈ * r^8 := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; decide)
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 4) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
  rw [show Nat.factorial 4 = 24 by decide, ENNReal.toReal_ofReal (by positivity)]
  norm_num [V₈]
  ring

theorem ball9 (hd : finrank ℝ E = 9) :
    volume.real (ball (0:E) 1) = V₉ := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 4) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one]
  rw [show Nat.doubleFactorial 9 = 945 by decide, ENNReal.toReal_ofReal (by positivity)]
  norm_num [V₉]

theorem annulus {S : Set E} {m n : ℝ} (hn : m ≤ n)
    (hs : ∀ v ∈ S, m ≤ ‖v‖^2 ∧ ‖v‖^2 < n) :
    volume.real S ≤ volume.real (ball (0:E) (√n)) - volume.real (ball (0:E) (√m)) := by
  rw [← measureReal_sdiff (ball_subset_ball (sqrt_le_sqrt hn)) measurableSet_ball
    (measure_ball_lt_top.ne)]
  apply measureReal_mono _ (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
  intro v hv
  obtain ⟨h₁, h₂⟩ := hs v hv
  simpa only [mem_sdiff,mem_ball,dist_zero_right,not_lt] using
    And.intro (Real.lt_sqrt_of_sq_lt h₂) ((sqrt_le_left (norm_nonneg v)).mpr h₁)

/-- Domain failing the one-line score test, including the boundary. -/
def miss (x : E) : Set E := {g | ‖g‖ < 1 ∧ ⟪x,g⟫^2 ≤ threshold * ‖g‖^2}

theorem meas_and {T : Type} [MeasurableSpace T] {p q : T → Prop}
    (hp : MeasurableSet {g | p g}) (hq : MeasurableSet {g | q g}) :
    MeasurableSet {g | p g ∧ q g} := hp.inter hq

omit [FiniteDimensional ℝ E] in
theorem miss_meas (x : E) : MeasurableSet (miss x) := by
  unfold miss
  refine meas_and (measurableSet_lt ?_ ?_) (measurableSet_le ?_ ?_) <;> fun_prop

theorem miss_bound (hd : finrank ℝ E = 9) {x : E} (hx : ‖x‖ = 1) :
    volume.real (miss x) ≤ V₉*(1-cap) := by
  have hfin : volume (miss x) ≠ ∞ :=
    measure_ne_top_of_subset (show miss x ⊆ ball 0 1 by
      intro g hg
      simpa only [mem_ball,dist_zero_right] using hg.1) measure_ball_lt_top.ne
  have slice (a : ℝ) (v : Rest x) (hv : v ∈ fiber x (miss x) a) :
      c * a^2 ≤ ‖v‖^2 ∧ ‖v‖^2 < 1-a^2 := by
    change ‖point x a v‖ < 1 ∧ ⟪x,point x a v⟫^2 ≤ threshold * ‖point x a v‖^2 at hv
    have h := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hv.1
    rw [length_sq hx] at h
    have he := hv.2
    rw [coord hx, length_sq hx] at he
    unfold threshold at he
    unfold c
    constructor <;> linarith
  refine (bound hx (miss_meas x) hfin le_rfl (sqrt_nonneg threshold)
    (fun a => V₈*((1-a^2)^4 - (c*a^2)^4)) (by fun_prop) ?_ ?_).trans score_integral
  · rintro a ⟨v,hv⟩
    have ht := (slice a v hv).1.trans_lt (slice a v hv).2
    refine ⟨abs_nonneg _, le_sqrt_of_sq_le ?_⟩
    rw [sq_abs]
    unfold c at ht
    unfold threshold
    linarith
  · intro a ha
    have ht := (le_sqrt (abs_nonneg a) threshold_pos.le).mp ha.2
    rw [sq_abs] at ht
    have hc : c*a^2 ≤ 1-a^2 := by unfold threshold at ht; unfold c; linarith
    have h0 := mul_nonneg c_pos.le (sq_nonneg a)
    refine (annulus hc (slice a)).trans (le_of_eq ?_)
    rw [ball8 (rest_dim hx hd) (sqrt_nonneg _), ball8 (rest_dim hx hd) (sqrt_nonneg _),
      show (8:ℕ) = 2*4 from rfl, pow_mul (√(1-a^2)), pow_mul (√(c*a^2)),
      sq_sqrt (h0.trans hc), sq_sqrt h0, sq_abs]
    ring

end PointCount.Weighted.Slice
end

/-! Two-dimensional slices for the charge and the rejection test. -/

@[expose] public noncomputable section

open MeasureTheory Module Submodule Set Metric Real
open scoped RealInnerProductSpace ENNReal

namespace PointCount.Weighted.Slice

abbrev Test := ℝ → ℝ → ℝ → Prop

def earlier : Test := fun a z _ => a < z

def discarded : Test := fun a z s => a + z < s

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cell (y : E) (a : ℝ) (P : Test) : Set E :=
  {v | ‖v‖^2 < c*a^2 ∧ P (a^2) (⟪y,v⟫^2) (‖v‖^2)}

def region (x y : E) (P : Test) : Set E :=
  {g | ‖g‖ < 1 ∧ threshold * ‖g‖^2 < ⟪x,g⟫^2 ∧
    P (⟪x,g⟫^2) (⟪y,g⟫^2) (‖g‖^2-⟪x,g⟫^2)}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cell_finite (y : E) (a : ℝ) (P : Test) : volume (cell y a P) ≠ ∞ := by
  apply measure_ne_top_of_subset _ (measure_ball_lt_top (μ := volume) (x := (0:E)) (r := √(c*a^2))).ne
  intro v hv
  rw [mem_ball,dist_zero_right]
  exact lt_sqrt_of_sq_lt hv.1

omit [FiniteDimensional ℝ E] in
theorem earlier_region_meas (x y : E) : MeasurableSet (region x y earlier) := by
  unfold region earlier
  refine meas_and (measurableSet_lt ?_ ?_)
    (meas_and (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_)) <;> fun_prop

omit [FiniteDimensional ℝ E] in
theorem discarded_region_meas (x y : E) : MeasurableSet (region x y discarded) := by
  unfold region discarded
  refine meas_and (measurableSet_lt ?_ ?_)
    (meas_and (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_)) <;> fun_prop

/-- Both tests require more squared length off the first axis than on
it. Once its absolute coordinate is fixed, discard the ambient ball
constraint and retain the threshold cone. -/
theorem outer {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0) (P : Test)
    (hm : MeasurableSet (region x y P))
    (need : ∀ a z s, z ≤ s → 0 ≤ z → P a z s → a < s)
    (W : ℝ → ℝ) (hw : Continuous W)
    (h : ∀ a : ℝ, 0 ≤ a →
       volume.real (cell (⟨y,mem_orthogonal_singleton_iff_inner_right.mpr ho⟩ : Rest x) a P) ≤ W a) :
    volume.real (region x y P) ≤ 2 * ∫ a in (0:ℝ)..l, W a := by
  have hfin : volume (region x y P) ≠ ∞ :=
    measure_ne_top_of_subset (show region x y P ⊆ ball 0 1 by
      intro g hg
      simpa only [mem_ball,dist_zero_right] using hg.1) measure_ball_lt_top.ne
  let z : Rest x := ⟨y,mem_orthogonal_singleton_iff_inner_right.mpr ho⟩
  have hz (a : ℝ) (v : Rest x) (hv : v ∈ fiber x (region x y P) a) :
      a^2+‖v‖^2 < 1 ∧ v ∈ cell z |a| P := by
    change ‖point x a v‖ < 1 ∧ threshold * ‖point x a v‖^2 < ⟪x,point x a v⟫^2 ∧
      P (⟪x,point x a v⟫^2) (⟪(z:E),point x a v⟫^2) (‖point x a v‖^2-⟪x,point x a v⟫^2) at hv
    have h1 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hv.1
    rw [length_sq hx, one_pow] at h1
    obtain ⟨-,h2,h3⟩ := hv
    rw [coord hx, length_sq hx] at h2
    rw [coord hx, length_sq hx, coord_rest, add_sub_cancel_left] at h3
    refine ⟨h1,?_⟩
    change ‖v‖^2 < c*|a|^2 ∧ P (|a|^2) _ _
    rw [sq_abs]
    refine ⟨?_,h3⟩
    unfold threshold at h2
    unfold c
    linarith
  refine bound hx hm hfin le_rfl l_pos.le W hw ?_ ?_
  · rintro a ⟨v,hv⟩
    obtain ⟨h1,_,h3⟩ := hz a v hv
    have h4 : ⟪z,v⟫^2 ≤ ‖v‖^2 := by
      have hyz : ‖z‖ = 1 := hy
      have := abs_real_inner_le_norm z v
      rw [hyz,one_mul] at this
      exact sq_le_sq.mpr (by simpa using this)
    have h5 := need _ _ _ h4 (sq_nonneg _) h3
    refine ⟨abs_nonneg _,le_of_sq_le_sq ?_ l_pos.le⟩
    rw [sq_abs] at h5 ⊢
    unfold l
    linarith
  · intro a _
    exact (measureReal_mono (fun v hv => (hz a v hv).2) (cell_finite z |a| P)).trans
      (h |a| (abs_nonneg a))

theorem room (a : ℝ) : c*a^2 ≤ a^2+(k*a)^2 := by
  unfold c k
  linarith only [sq_nonneg a]

theorem earlier_cell (hd : finrank ℝ E = 8) {y : E} (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) :
    volume.real (cell y a earlier) ≤ (2*V₇*k^9/9)*a^8 := by
  have hm : MeasurableSet (cell y a earlier) := by
    unfold cell earlier
    refine meas_and (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
  have hs (z : ℝ) (w : Rest y) (hw : w ∈ fiber y (cell y a earlier) z) :
      a < |z| ∧ ‖w‖^2 < (k*a)^2-2*a*(|z|-a) := by
    change ‖point y z w‖^2 < c*a^2 ∧ a^2 < ⟪y, point y z w⟫^2 at hw
    rw [length_sq hy, coord hy] at hw
    constructor
    · exact (sq_lt_sq₀ ha (abs_nonneg _)).mp (by rw [sq_abs]; exact hw.2)
    · nlinarith only [hw.1, room a, sq_nonneg (|z|-a), sq_abs z]
  have hu : a ≤ a+k^2*a/2 := le_add_of_nonneg_right (by positivity)
  refine (bound hy hm (cell_finite y a earlier) ha hu
    (fun z => V₇ * (√((k*a)^2-2*a*(z-a)))^7) (by fun_prop) ?_ ?_).trans (root_integral ha).le
  · rintro z ⟨w,hw⟩
    obtain ⟨lo,hi⟩ := hs z w hw
    refine ⟨lo.le,?_⟩
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_left h.le ha,sq_nonneg ‖w‖,hi]
  · intro z _
    rw [← ball7 (rest_dim hy hd) (sqrt_nonneg _)]
    apply measureReal_mono _ measure_ball_lt_top.ne
    intro w hw
    rw [mem_ball,dist_zero_right]
    exact lt_sqrt_of_sq_lt (hs z w hw).2

private theorem annulus_width {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    r^7 - a^7 ≤ 7/2*r^5*(r^2-a^2) := by
  have hp : 0 ≤ (a-r)^2*(2*a^5+4*a^4*r+6*a^3*r^2+8*a^2*r^3+10*a*r^4+5*r^5) :=
    by positivity
  linarith only [hp]

theorem discarded_cell (hd : finrank ℝ E = 8) {y : E} (hy : ‖y‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) :
    volume.real (cell y a discarded) ≤ (14*V₇*b^5*k^3/3)*a^8 := by
  have hm : MeasurableSet (cell y a discarded) := by
    unfold cell discarded
    refine meas_and (measurableSet_lt ?_ ?_) (measurableSet_lt ?_ ?_) <;> fun_prop
  have hs (z : ℝ) (w : Rest y) (hw : w ∈ fiber y (cell y a discarded) z) :
      a^2 < ‖w‖^2 ∧ ‖w‖^2 < c*a^2-z^2 := by
    change ‖point y z w‖^2 < c*a^2 ∧ a^2 + ⟪y, point y z w⟫^2 < ‖point y z w‖^2 at hw
    rw [length_sq hy, coord hy] at hw
    constructor <;> linarith only [hw.1,hw.2]
  have hka := mul_nonneg k_pos.le ha
  have hba := mul_nonneg b_pos.le ha
  refine (bound hy hm (cell_finite y a discarded) le_rfl hka
    (fun z => V₇*(7/2)*(b*a)^5*((k*a)^2-z^2)) (by fun_prop) ?_ ?_).trans (deletion_integral a).le
  · rintro z ⟨w,hw⟩
    obtain ⟨lo,hi⟩ := hs z w hw
    exact ⟨abs_nonneg _,le_of_sq_le_sq (by rw [sq_abs]; linarith [room a]) hka⟩
  · intro z hz
    have hz' := pow_le_pow_left₀ (abs_nonneg z) hz.2 2
    by_cases he : (fiber y (cell y a discarded) z).Nonempty
    · obtain ⟨w,hw⟩ := he
      let r := √(c*a^2-z^2)
      have hn := ((hs z w hw).1.trans (hs z w hw).2).le
      have hr : 0 ≤ r := sqrt_nonneg _
      have hr2 : r^2 = c*a^2-z^2 := sq_sqrt ((sq_nonneg _).trans hn)
      have hrb : r ≤ b*a := by
        apply le_of_sq_le_sq _ hba
        rw [hr2]
        unfold c b
        linarith only [sq_nonneg a,sq_nonneg z]
      have hAnn := annulus hn
        (fun v hv => And.intro (hs z v hv).1.le (hs z v hv).2)
      rw [ball7 (rest_dim hy hd) hr, sqrt_sq ha, ball7 (rest_dim hy hd) ha] at hAnn
      refine hAnn.trans ?_
      rw [← mul_sub, mul_assoc V₇, mul_assoc V₇]
      apply mul_le_mul_of_nonneg_left _ V₇_pos.le
      refine (annulus_width ha hr).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrb 5) (by norm_num))
        (by rw [hr2,sq_abs]; linarith only [room a]) (by rw [hr2]; linarith)
        (by positivity)
    · rw [not_nonempty_iff_eq_empty.mp he, measureReal_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg V₇_pos.le (by norm_num)) (pow_nonneg hba _))
        (sub_nonneg.mpr hz')

theorem joint_bound (hd : finrank ℝ E = 9) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0) :
    volume.real (region x y earlier) ≤ V₉ * joint := by
  refine (outer hx hy ho earlier (earlier_region_meas x y)
    (fun _ _ _ h _ h' => lt_of_lt_of_le h' h)
    (fun a => (2*V₇*k^9/9)*a^8) (by fun_prop) ?_).trans joint_integral
  exact earlier_cell (rest_dim hx hd) (y := ⟨y,mem_orthogonal_singleton_iff_inner_right.mpr ho⟩) hy

theorem reject_bound (hd : finrank ℝ E = 9) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0) :
    volume.real (region x y discarded) ≤ V₉ * reject := by
  refine (outer hx hy ho discarded (discarded_region_meas x y)
    (fun _ _ _ _ hn h => lt_of_le_of_lt (le_add_of_nonneg_right hn) h)
    (fun a => (14*V₇*b^5*k^3/3)*a^8) (by fun_prop) ?_).trans reject_integral
  exact discarded_cell (rest_dim hx hd) (y := ⟨y,mem_orthogonal_singleton_iff_inner_right.mpr ho⟩) hy

end PointCount.Weighted.Slice
end
