module

public import FiniteBorsuk.HeightMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Lebesgue volumes and face strips of the nine-dimensional cubes.
The grid is half-open. Eligible centers instead satisfy closed inequalities.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace FiniteBorsuk.Height

abbrev Corner := Fin 9 → ℝ

def cube (a : Corner) (r : ℝ) : Set Space :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (a i) (a i + r))

def inside (a : Corner) (r s : ℝ) : Set Space :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => Icc (a i + s) (a i + r - s))

theorem cube_iff {x : Space} {a : Corner} {r : ℝ} :
    x ∈ cube a r ↔ ∀ i, a i ≤ x i ∧ x i < a i + r :=
  mem_univ_pi

theorem inside_iff {x : Space} {a : Corner} {r s : ℝ} :
    x ∈ inside a r s ↔ ∀ i, a i + s ≤ x i ∧ x i ≤ a i + r - s :=
  mem_univ_pi

theorem measurable_cube (a : Corner) (r : ℝ) : MeasurableSet (cube a r) :=
  (PiLp.volume_preserving_ofLp (Fin 9)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

theorem cube_volume (a : Corner) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube a r) = r^9 := by
  rw [Measure.real,cube,(PiLp.volume_preserving_ofLp (Fin 9)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico_toReal (fun i => le_add_of_nonneg_right hr)]
  simp

theorem cube_finite (a : Corner) (r : ℝ) : volume (cube a r) ≠ ⊤ := by
  rw [cube,(PiLp.volume_preserving_ofLp (Fin 9)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [add_sub_cancel_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem compact_inside (a : Corner) (r s : ℝ) : IsCompact (inside a r s) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 9 => ℝ)).toHomeomorph
  have h : inside a r s = e ⁻¹' Icc (fun i => a i + s) (fun i => a i + r - s) := by
    ext x
    rw [inside_iff]
    exact forall_and
  rw [h]
  exact e.isCompact_preimage.mpr isCompact_Icc

theorem shift_inside {a : Corner} {r s : ℝ} {x z : Space} (hx : x ∈ inside a r s)
    (hz : z ∈ ball (0 : Space) s) : x + z ∈ cube a r := by
  rw [mem_ball_zero_iff] at hz
  apply cube_iff.mpr
  intro i
  have h := (PiLp.norm_apply_le z i).trans_lt hz
  rw [Real.norm_eq_abs, abs_lt] at h
  change a i ≤ x i + z i ∧ x i + z i < a i + r
  constructor <;> linarith [inside_iff.mp hx i]

theorem inside_cube (a : Corner) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    inside a r s ⊆ cube a r := by
  intro x hx
  simpa using shift_inside hx (mem_ball_self hs)

theorem distance_of_coord {x y : Space} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |x i - y i| ≤ r) : dist x y ≤ 3*r := by
  have bound : dist x y ^ 2 ≤ (3*r)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 9, r^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = _ := by simp; ring
  exact le_of_sq_le_sq bound (by positivity)

theorem cube_distance {a : Corner} {x y : Space} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cube a r) (hy : y ∈ cube a r) : dist x y ≤ 3*r := by
  apply distance_of_coord hr
  intro i
  rw [abs_le]
  constructor <;> linarith [cube_iff.mp hx i,cube_iff.mp hy i]

private theorem strip_powers {r s : ℝ} (hs : 0 ≤ s) (h : 2*s ≤ r) (n : ℕ) :
    r^(n+1) - (r-2*s)^(n+1) ≤ (n+1:ℕ) * (2*s) * r^n := by
  have h0 : 0 ≤ 2*s := by positivity
  have hr := h0.trans h
  have hl := sub_nonneg.mpr h
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := mul_le_mul_of_nonneg_left ih hr
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl (sub_le_self r h0) (n+1)) h0
    push_cast at ha ⊢
    rw [pow_succ r (n+1),pow_succ (r-2*s) (n+1)]
    rw [pow_succ r n] at ha hb ⊢
    linarith only [ha,hb]

theorem strip_bound (a : Corner) {r s : ℝ} (hs : 0 < s) (h : 2*s ≤ r) :
    volume.real (cube a r \ inside a r s) ≤ 18*s*r^8 := by
  have hr : 0 ≤ r := (by positivity : 0 ≤ 2*s).trans h
  have sub : cube (fun i => a i + s) (r-2*s) ⊆ inside a r s := by
    intro x hx
    refine inside_iff.mpr fun i => ?_
    obtain ⟨l,u⟩ := cube_iff.mp hx i
    exact ⟨l,by linarith⟩
  have lower := measureReal_mono sub (compact_inside _ _ _).measure_ne_top (μ := volume)
  rw [cube_volume _ (sub_nonneg.mpr h)] at lower
  rw [measureReal_sdiff (inside_cube a r hs) (compact_inside a r s).measurableSet
    (cube_finite _ _),cube_volume _ hr]
  have hp := strip_powers hs.le h 8
  norm_num at hp
  linarith only [lower,hp]

end FiniteBorsuk.Height
