import FiniteBorsuk.HeightCoupling
import FiniteBorsuk.HeightAggregate

/-! When a two-ball measure has dominated marginals, two good centers
force simultaneous survival above the threshold. No independence
between the two real displacements or the two digits is needed. -/

noncomputable section
open PointCount PointCount.Scales Set Metric MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height

def ballMass (s : ℝ) := volume.real (ball (0:Space) s)

theorem ballMass_eq (x : Space) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x s) = ballMass s := by
  unfold ballMass
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,ball_volume x hs.le,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0:Space) s,ball_volume 0 hs.le]

theorem ballMass_pos {s : ℝ} (hs : 0 < s) : 0 < ballMass s :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne

variable {ι : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def miss (x : Space) (s : ℝ) (f : Space → ι → ℝ) (v : ι) :=
  volume.real ((high f v)ᶜ ∩ ball x s)

theorem miss_fraction {i : ℕ} {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f))
    {x : Space} (hx : x ∈ goodCenters i f) :
    avg (miss x (s i) f) ≤ 498/1000 * ballMass (s i) := by
  have rate := (test_goodCenters hf hx).2
  let g := fun v => volume.real (high f v ∩ ball x (s i))
  change 502/1000 ≤ avg (fun v => (ballMass (s i))⁻¹ * g v) at rate
  rw [avg_mul,← div_eq_inv_mul,le_div_iff₀ (ballMass_pos (s_pos i))] at rate
  have eq : miss x (s i) f = fun v => ballMass (s i) - g v := by
    funext v
    have h := measureReal_inter_add_sdiff (μ := volume) (s := ball x (s i))
      (high_measurable hf v) measure_ball_lt_top.ne
    rw [inter_comm,sdiff_eq,inter_comm (ball x _),ballMass_eq x (s_pos i)] at h
    exact eq_sub_of_add_eq' h
  rw [eq,avg_sub,avg_const]
  linarith only [rate]

structure Matched (x y : Space) (s : ℝ) where
  μ : Measure (Space × Space)
  finite : IsFiniteMeasure μ
  lower : 999/1000 * ballMass s ≤ μ.real univ
  fst : ∀ A : Set Space, MeasurableSet A → μ.real (Prod.fst ⁻¹' A) ≤ volume.real (A ∩ ball x s)
  snd : ∀ A : Set Space, MeasurableSet A → μ.real (Prod.snd ⁻¹' A) ≤ volume.real (A ∩ ball y s)

namespace Matched
variable {x y : Space} {s : ℝ} (p : Matched x y s)

theorem pair_lower {A B : Set Space} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    999/1000 * ballMass s - volume.real (Aᶜ ∩ ball x s) - volume.real (Bᶜ ∩ ball y s) ≤
      p.μ.real (A ×ˢ B) := by
  have sub : univ ⊆ (A ×ˢ B) ∪ (Prod.fst ⁻¹' Aᶜ) ∪ (Prod.snd ⁻¹' Bᶜ) := by
    intro z _
    by_cases a : z.1 ∈ A
    · by_cases b : z.2 ∈ B
      · exact Or.inl (Or.inl ⟨a,b⟩)
      · exact Or.inr b
    exact Or.inl (Or.inr a)
  have := p.finite
  have le := p.lower.trans ((measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (p.fst _ ha.compl)))
      (p.snd _ hb.compl))))
  linarith only [le]

theorem simultaneous (law : Coupling ι) {i : ℕ} (m : Matched x y (Scales.s i))
    {f : Space → ι → ℝ} (hf : Measurable (Function.uncurry f))
    (hx : x ∈ goodCenters i f) (hy : y ∈ goodCenters i f) :
    law.lam * (3/1000 * ballMass (Scales.s i)) ≤
      law.total (fun a b => m.μ.real (high f a ×ˢ high f b)) :=
  law.joint _ _ _ (miss_fraction hf hx) (miss_fraction hf hy)
    (fun a b => m.pair_lower (high_measurable hf a) (high_measurable hf b))

end Matched
end FiniteBorsuk.Height
