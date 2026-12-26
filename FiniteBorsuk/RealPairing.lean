module

public import FiniteBorsuk.RealHaar
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# From pairs with congruent chart values to a common real slice

Here G(b,b') stands for the real incidence of the slices marked by b,b'.
The input still needed is decay of the normalized *pair* integrals,
along with measurability, integrability, and continuity of the correlation.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact

namespace System

variable {n : ℕ} (A : System n)

/-- The actual congruences on the dot product of the two chart values. -/
def paired (j : ℕ) (b b' : A.Params) : Prop :=
  ∀ p : primesThrough j, PadicInt.toZModPow j
    ((A p.val).plane.chart (b p.val) ⬝ᵥ (A p.val).plane.chart (b' p.val)) = 0

theorem paired_shift (j : ℕ) (b c : A.Params) :
    A.paired j b (b + c) ↔ c ∈ A.zeros (primesThrough j) j := by
  rw [zeros, Set.mem_iInter]
  unfold paired
  apply forall_congr'
  intro p
  change PadicInt.toZModPow j
    ((A p.val).plane.chart (b p.val) ⬝ᵥ (A p.val).plane.chart (b p.val + c p.val)) = 0 ↔
    PadicInt.toZModPow j (2 * Q (c p.val)) = 0
  rw [dotProduct_comm, Plane.chart_dot, Submodule.coe_add, add_sub_cancel_left,
    neg_mul, map_neg, neg_eq_zero]
  rfl

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

def correlation (G : A.Params → A.Params → ℝ) (c : A.Params) : ℝ :=
  ∫ b, G b (b + c) ∂A.law

def pairIntegral (G : A.Params → A.Params → ℝ) (j : ℕ) : ℝ :=
  (∏ p ∈ primesThrough j, ((p.val^j : ℕ) : ℝ)) *
    ∫ b, ∫ b', if A.paired j b b' then G b b' else 0 ∂A.law ∂A.law

theorem shift_integral (G : A.Params → A.Params → ℝ)
    (hi : Integrable (fun z : A.Params × A.Params => G z.2 (z.2 + z.1)) (A.law.prod A.law))
    (j : ℕ) :
    ∫ c, A.correlation G c ∂A.η j = A.pairIntegral G j := by
  let Z := A.zeros (primesThrough j) j
  have hZ : MeasurableSet Z := (A.zeros_closed _ _).measurableSet
  let H (c b : A.Params) := Z.indicator (fun t => G b (b + t)) c
  have hH : Integrable (Function.uncurry H) (A.law.prod A.law) := by
    have h := hi.indicator (measurable_fst hZ)
    have he : Function.uncurry H =
        (Prod.fst ⁻¹' Z).indicator (fun z : A.Params × A.Params => G z.2 (z.2 + z.1)) := by
      ext z
      simp [Function.uncurry, H, Set.indicator_apply]
    exact he.symm ▸ h
  have he (b : A.Params) :
      (∫ c, H c b ∂A.law) = ∫ b', if A.paired j b b' then G b b' else 0 ∂A.law := by
    rw [← integral_add_left_eq_self (fun b' => if A.paired j b b' then G b b' else 0) b]
    apply integral_congr_ae
    filter_upwards with c
    simp only [H, Z, Set.indicator_apply, paired_shift]
  unfold η incidence pairIntegral correlation
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_prod]
  simp only [NNReal.coe_natCast]
  congr 1
  rw [← integral_integral_indicator (fun c b => G b (b + c)) hZ]
  change ∫ c, ∫ b, H c b ∂A.law ∂A.law = _
  rw [integral_integral_swap hH]
  simp only [he]

/-- Decay of the chart-pair integrals gives zero incidence on almost
every identical slice, even though this diagonal has zero product measure. -/
theorem zero_on_slices (G : A.Params → A.Params → ℝ)
    (hi : Integrable (fun z : A.Params × A.Params => G z.2 (z.2 + z.1)) (A.law.prod A.law))
    (hd : Integrable (fun b => G b b) A.law)
    (hn : ∀ b b', 0 ≤ G b b') (hc : Continuous (A.correlation G))
    (hz : Tendsto (A.pairIntegral G) atTop (𝓝 0)) :
    ∀ᵐ b ∂A.law, G b b = 0 := by
  have h := A.diagonal hc (fun c => integral_nonneg (fun b => hn b (b + c)))
    (by simp only [A.shift_integral G hi]; exact hz)
  have hzero : ∫ b, G b b ∂A.law = 0 := by simpa [correlation] using h
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun b => hn b b) hd).mp hzero

end System
end FiniteBorsuk.RealTransfer
