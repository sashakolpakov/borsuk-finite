module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Scalar variations at a local maximum

The profile needs a derivative only near the mass at the maximum.
Differentiating the first variation there gives the second variation
with the contribution of a separate perturbation.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Profile

open Filter Topology

private theorem second_nonpos {L : ℝ → ℝ} (hm : IsLocalMax L 0) (hc : ContinuousAt L 0) :
    deriv (deriv L) 0 ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have hl : L =ᶠ[𝓝 0] (fun _ => L 0) := by
    filter_upwards [hm, hmin] with y hy hy' using le_antisymm hy hy'
  rw [hl.deriv.deriv_eq] at h
  simp at h

theorem at_max {f g p H : ℝ → ℝ} {a b u v ε : ℝ}
    (hm : IsLocalMax (fun t => H (f t) + g t + ε * p t) 0)
    (hf : ∀ t, DifferentiableAt ℝ f t) (hg : ∀ t, DifferentiableAt ℝ g t)
    (hp : ∀ t, DifferentiableAt ℝ p t)
    (hH : ∀ᶠ x in 𝓝 (f 0), DifferentiableAt ℝ H x)
    (hH2 : HasDerivAt (deriv H) b (f 0)) (hH1 : HasDerivAt H a (f 0))
    (hf2 : HasDerivAt (deriv f) u 0) (hg2 : HasDerivAt (deriv g) v 0)
    (hp2 : DifferentiableAt ℝ (deriv p) 0) :
    a * deriv f 0 + deriv g 0 + ε * deriv p 0 = 0 ∧
      b * (deriv f 0)^2 + a * u + v + ε * deriv (deriv p) 0 ≤ 0 := by
  let L (t : ℝ) := H (f t) + g t + ε * p t
  have hd : HasDerivAt L (a * deriv f 0 + deriv g 0 + ε * deriv p 0) 0 :=
    ((hH1.comp 0 (hf 0).hasDerivAt).add (hg 0).hasDerivAt).add
      ((hp 0).hasDerivAt.const_mul ε)
  refine ⟨hd.deriv.symm.trans hm.deriv_eq_zero, ?_⟩
  have he : deriv L =ᶠ[𝓝 0] fun t =>
      deriv H (f t) * deriv f t + deriv g t + ε * deriv p t := by
    filter_upwards [(hf 0).continuousAt.eventually hH] with t ht
    exact (((ht.hasDerivAt.comp t (hf t).hasDerivAt).add (hg t).hasDerivAt).add
      ((hp t).hasDerivAt.const_mul ε)).deriv
  have hd₂ : HasDerivAt (deriv L)
      (b * deriv f 0 * deriv f 0 + deriv H (f 0) * u + v + ε * deriv (deriv p) 0) 0 :=
    ((((hH2.comp 0 (hf 0).hasDerivAt).mul hf2).add hg2).add
      (hp2.hasDerivAt.const_mul ε)).congr_of_eventuallyEq he
  have hmax := second_nonpos (L := L) hm hd.continuousAt
  rw [hd₂.deriv, hH1.deriv, mul_assoc b, ← sq] at hmax
  exact hmax

end FiniteBorsuk.Hurwitz.Profile
