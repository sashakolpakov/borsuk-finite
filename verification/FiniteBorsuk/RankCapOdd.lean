module

public import FiniteBorsuk.RankCapProfile
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Detection of odd leading terms by dual deformations

If a radial imbalance starts in odd degree j, its two evaluations
at t and -t cancel in that degree. The next coefficient must be
nonpositive, provided that the linear imbalance vanishes.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace FiniteBorsuk.RankCap.Beta

variable (p : Beta)

theorem half_int : p.B (1/2) ∈ Ioo (0:ℝ) 1 := by
  have h : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  constructor
  · simpa only [p.B_one] using p.strictAntiOn_B h (right_mem_Icc.mpr zero_le_one)
      (by norm_num : (1/2:ℝ) < 1)
  · simpa only [p.B_zero] using p.strictAntiOn_B (left_mem_Icc.mpr zero_le_one) h
      (by norm_num : (0:ℝ) < 1/2)

theorem deriv_half : deriv p.h (p.B (1/2)) = 1 := by
  rw [p.deriv_h p.half_int,p.invB_B (by norm_num)]
  norm_num

theorem lower_quad : ∃ C : ℝ, ∀ᶠ x in 𝓝 (p.B (1/2)),
    1 - p.B (1/2) + (x-p.B (1/2)) - C * (x-p.B (1/2))^2 ≤ p.h x := by
  let a := p.B (1/2)
  let C := 1 - deriv (deriv p.h) a / 2
  let g (x : ℝ) := p.h x - x + C * (x-a)^2
  have hg : deriv g =ᶠ[𝓝 a] fun x => deriv p.h x - 1 + C * (2*(x-a)) := by
    filter_upwards [Ioo_mem_nhds p.half_int.1 p.half_int.2] with x hx
    have h := (p.hasDerivAt_h hx).differentiableAt.hasDerivAt
    have h' := ((h.sub (hasDerivAt_id' x)).add
      ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul C)).deriv
    simpa [g] using! h'
  have hz : deriv g a = 0 := by
    rw [hg.eq_of_nhds,show deriv p.h a = 1 from p.deriv_half,sub_self,sub_self]
    ring
  have h₁ := (p.hasDerivAt_deriv_h p.half_int).differentiableAt.hasDerivAt
  have h₂ : 0 < deriv (deriv g) a := by
    rw [hg.deriv_eq]
    have hd : HasDerivAt (fun x => deriv p.h x - 1 + C * (2*(x-a)))
        (deriv (deriv p.h) a + C * (2*1)) a := ((h₁.sub_const 1).add
      ((((hasDerivAt_id' a).sub_const a).const_mul 2).const_mul C))
    rw [hd.deriv]; unfold C; linarith
  have hl := isLocalMin_of_deriv_deriv_pos h₂ hz (by
    unfold g
    exact (p.continuous_h.continuousAt.sub continuousAt_id).add
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)))
  refine ⟨C, ?_⟩
  filter_upwards [hl] with x hx
  change p.h a - a + C*(a-a)^2 ≤ p.h x - x + C*(x-a)^2 at hx
  unfold a at hx
  rw [h_half] at hx
  linarith

theorem odd_test {j : ℕ} (hj : Odd j) {L : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt L d 0)
    (hz : j = 1 → L 0 = 0)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), p.h (p.B (1/2) + t^j * L t) + (p.B (1/2) + (-t)^j * L (-t)) ≤ 1) :
    d ≤ 0 := by
  let a := p.B (1/2)
  obtain ⟨C,hC⟩ := p.lower_quad
  have hj0 : j ≠ 0 := by obtain ⟨k,h⟩ := hj; omega
  have hlim : Tendsto (fun t => a + t^j * L t) (𝓝 (0:ℝ)) (𝓝 a) := by
    have h : ContinuousAt (fun t : ℝ => a + t^j * L t) 0 :=
      continuousAt_const.add ((continuousAt_id.pow j).mul hd.continuousAt)
    simpa [hj0] using h.tendsto
  have hf : HasDerivAt (fun t => L t - L (-t)) (d - d*(-1)) 0 := by
    have h : HasDerivAt L d (- (0:ℝ)) := by simpa
    exact hd.sub (h.comp 0 (hasDerivAt_id' (0:ℝ)).neg)
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  have hr : Tendsto (fun t : ℝ => C*t^(j-1)*(L t)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : C * (0:ℝ)^(j-1)*(L 0)^2 = 0 := by
      by_cases he : j = 1
      · simp [hz he]
      · simp [show j-1 ≠ 0 by omega]
    have ha : ContinuousAt (fun t : ℝ => C*t^(j-1)*(L t)^2) 0 :=
      (continuousAt_const.mul (continuousAt_id.pow _)).mul (hd.continuousAt.pow 2)
    have ht := ha.tendsto
    rw [h] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hres : d - d*(-1) ≤ 0 := by
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds hi,nhdsWithin_le_nhds (hlim.eventually hC)] with t ht hs hb
    change 0 < t at ht
    dsimp only [a] at hb
    rw [hj.neg_pow t] at hs
    have he : t^j * (L t - L (-t)) ≤ C*(t^j * L t)^2 := by linarith
    have hr' : L t - L (-t) ≤ C*t^(j-1)*L t^2*t := by
      apply le_of_mul_le_mul_left _ (pow_pos ht j)
      convert he using 1
      rw [show t^j = t^(j-1)*t by rw [← pow_succ,show j-1+1 = j by omega]]
      ring
    simpa [slope_def_field] using (div_le_iff₀ ht).mpr hr'
  linarith

end FiniteBorsuk.RankCap.Beta
