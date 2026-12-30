import FiniteBorsuk.HeightMatchedMass
import FiniteBorsuk.HeightInitial

/-! Recover the mass of simultaneous survival in the original
unnormalized incidence measure at any pair of good centers. -/

noncomputable section
open PointCount PointCount.Scales SieveData Configuration MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.Height

theorem s_tiny (i : ℕ) : (s i : ℝ) ≤ 1/10^9 := by
  rw [s,one_div]
  apply (inv_le_inv₀ (Nat.cast_pos.mpr (invS_pos i)) (by norm_num)).mpr
  exact_mod_cast (show 10^9 ≤ invS i from invS_lower _)

theorem core_shell {i : ℕ} {x : Space} (hx : x ∈ core (r i)) :
    closedBall x (1.01 * s i) ⊆ shell := by
  intro z hz
  have d := abs_le.mp ((abs_norm_sub_norm_le z x).trans (mem_closedBall.mp hz))
  constructor <;> linarith only [d.1,d.2,hx.1,hx.2,s_small i,s_pos i]

theorem small_ball_core {i : ℕ} {x : Space} (hx : x ∈ core (r i)) :
    ball x (s i) ⊆ shell :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [s_pos i]))).trans
    (core_shell hx)

theorem ball_mass_lower {s : ℝ} (hs : 0 < s) : 3*s^9 ≤ ballMass s := by
  rw [ballMass,← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ball_volume _ hs.le,
    mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (3:ℝ) ≤ 31/10).trans unit_ball_bounds.1)
    (by positivity)

variable {ι : Type} [Fintype ι]

theorem Coupling.total_mul (law : Coupling ι) (c : ℝ) (f : ι → ι → ℝ) :
    law.total (fun a b => c * f a b) = c * law.total f := by
  unfold total
  simp_rw [mul_left_comm _ c (f _ _),avg_mul]

theorem Coupling.total_const_sub [Nonempty ι] (law : Coupling ι) (c : ℝ) (f : ι → ι → ℝ) :
    law.total (fun a b => f a b - c) = law.total f - law.lam*c := by
  rw [law.sub f (fun _ _ => c),law.const]

variable [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem high_pairs (law : Coupling ι) {i : ℕ} {x y : Space} (p : Slices x y (s i))
    {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f))
    (hx : x ∈ goodCenters i f) (hy : y ∈ goodCenters i f)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    law.lam * (5/1000 * (3/1000) * 3) * s i ^ 17 ≤
      law.total (fun a b => p.Λ.real (high f a ×ˢ high f b)) := by
  have xl := (test_goodCenters hf hx).1
  have yl := (test_goodCenters hf hy).1
  have ny : 0 < ‖y‖ := lt_of_lt_of_le (by linarith [r_pos i]) yl.1
  let m := p.matched (s_pos i) (s_tiny i) ny hne ho (small_ball_core xl) (small_ball_core yl)
  let F := fun a b => m.μ.real (high f a ×ˢ high f b)
  have cmp (a b : ι) :
      floorDensity (s i) * F a b ≤ p.Λ.real (high f a ×ˢ high f b) :=
    (p.divisor (s_pos i)).compare ((high_measurable hf a).prod (high_measurable hf b))
  have joint := Matched.simultaneous law m hf hx hy
  have lam := (by norm_num : (0:ℝ) ≤ 1/2).trans law.mass
  have h := law.mono (f := fun a b => floorDensity (s i) * F a b)
    (g := fun a b => p.Λ.real (high f a ×ˢ high f b)) cmp
  rw [law.total_mul] at h
  apply le_trans _ h
  have fpos := (floor_pos (s_pos i)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left joint fpos)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ball_mass_lower (s_pos i)) (by norm_num : (0:ℝ) ≤ 3/1000))
      lam) fpos)
  unfold floorDensity
  exact le_of_eq (by ring)

end FiniteBorsuk.Height
