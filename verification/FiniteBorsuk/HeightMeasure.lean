module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Reduction

/-! The real annulus and the volume normalization in Section 7.1. -/

@[expose] public noncomputable section
open Set Metric MeasureTheory

namespace FiniteBorsuk.Height

abbrev Space := EuclideanSpace ℝ (Fin 9)
def shell : Set Space := {x | ‖x‖ ∈ Icc (1/2 : ℝ) 1}
def V := volume.real shell
def alpha : ℝ := 1 - 177 / (128 * Real.sqrt 2)

theorem alpha_nonneg : 0 ≤ alpha := by
  have hs : (177 : ℝ) ≤ 128 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  unfold alpha
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hs))

theorem alpha_identity : 2 * (128 * (1-alpha))^2 = 177^2 := by
  unfold alpha
  have h : Real.sqrt 2 ≠ 0 := by positivity
  rw [sub_sub_cancel]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem shell_eq : shell =
    closedBall (0 : Space) 1 \ ball (0 : Space) (1/2) := by
  ext x
  simp [shell, mem_closedBall, mem_ball, and_comm]

theorem compact_shell : IsCompact shell := by
  rw [shell_eq]
  exact (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl

theorem ball_volume (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r^9 * volume.real (ball (0 : Space) 1) := by
  simpa [Space] using (volume : Measure Space).addHaar_real_closedBall x hr

theorem shell_volume : V = (511/512) * volume.real (ball (0 : Space) 1) := by
  have h := measureReal_inter_add_sdiff (μ := (volume : Measure Space))
    (s := closedBall (0 : Space) 1) (isOpen_ball (x := (0 : Space)) (ε := (1/2 : ℝ))).measurableSet
    (isCompact_closedBall _ _).measure_ne_top
  have sub : ball (0 : Space) (1/2) ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  rw [inter_eq_self_of_subset_right sub, ← shell_eq, ball_volume _ (by norm_num),
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : Space) (1/2),
    ball_volume _ (by norm_num)] at h
  unfold V
  linarith

theorem V_pos : 0 < V := by
  rw [shell_volume]
  have h : 0 < volume.real (ball (0 : Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num : (0:ℝ) < 1)).ne'
      measure_ball_lt_top.ne
  positivity

theorem ball_ratio (x : Space) {a : ℕ} (ha : 0 < a) :
    3 * (a:ℝ)^9 * volume.real (closedBall x (3 / (a:ℝ))) ≤ 4 * 3^9 * V := by
  rw [ball_volume _ (by positivity), shell_volume]
  have e : 3 * (a:ℝ)^9 * ((3 / (a:ℝ))^9 * volume.real (ball (0 : Space) 1)) =
      3 * 3^9 * volume.real (ball (0 : Space) 1) := by
    field_simp
  rw [e]
  linarith [measureReal_nonneg (μ := (volume : Measure Space)) (s := ball 0 1)]

/-- A good center is retained precisely when it has a good perpendicular
partner at the same radius. -/
def kept (G : Set Space) : Set Space :=
  {x | x ∈ G ∧ ∃ y ∈ G, ‖x‖ = ‖y‖ ∧ inner ℝ x y = 0}

theorem compact_kept {G : Set Space} (hG : IsCompact G) : IsCompact (kept G) := by
  let Q : Set (Space × Space) :=
    {p | ‖p.1‖ = ‖p.2‖ ∧ inner ℝ p.1 p.2 = 0}
  have hc : IsClosed Q := (isClosed_eq continuous_fst.norm continuous_snd.norm).inter
    (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const)
  have he : kept G = Prod.fst '' ((G ×ˢ G) ∩ Q) := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,eq,perp⟩
      exact ⟨(x,y), ⟨⟨hx,hy⟩,eq,perp⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,eq,perp⟩,rfl⟩
      exact ⟨hx,y,hy,eq,perp⟩
  rw [he]
  exact ((hG.prod hG).inter_right hc).image continuous_fst

end FiniteBorsuk.Height
