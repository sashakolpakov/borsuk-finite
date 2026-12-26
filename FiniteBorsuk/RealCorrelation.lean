module

public import FiniteBorsuk.RealPairing
public import FiniteBorsuk.Incidence

/-!
# Connecting the real local calculation to the abstract transfer

The inversion hypothesis concerns pairs of chart values subject to exact
finite congruences. The shift identity and the local estimates derive the
needed statements about the restricted Haar measures.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer.System

open MeasureTheory Filter Topology

variable {n : ℕ} (A : System n) [MeasurableSpace A.Params] [BorelSpace A.Params]

def incidence_data {T : Type*} [MeasurableSpace T] {ν : Measure T} {k : T → ℝ}
    {mass α : ℝ} (cut : ℕ → Set T) (hcut : ∀ j, MeasurableSet (cut j))
    (hex : ∀ᵐ t ∂ν, ∀ᶠ j in atTop, t ∈ cut j) (hk : Integrable k ν)
    (G : A.Params → A.Params → ℝ)
    (hi : Integrable (fun z : A.Params × A.Params => G z.2 (z.2 + z.1)) (A.law.prod A.law))
    (hd : Integrable (fun b => G b b) A.law)
    (hn : ∀ b b', 0 ≤ G b b') (hc : Continuous (A.correlation G))
    (hinv : ∀ j, A.pairIntegral G j = ∫ t, (cut j).indicator k t ∂ν)
    (m : A.Params → ℝ) (hm : Integrable m A.law) (heq : mass = ∫ b, m b ∂A.law)
    (hcap : ∀ᵐ b ∂A.law, G b b = 0 → m b ≤ α) :
    Transfer.Incidence ν k A.η 0 A.law mass α where
  cutoff := cut
  measurable := hcut
  exhaust := hex
  integrable := hk
  F := A.correlation G
  continuous := hc
  nonneg c := integral_nonneg (fun b => hn b (b + c))
  finite j := by
    let := A.compact
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  inversion j := (A.shift_integral G hi j).trans (hinv j)
  sliceMass := m
  slicePairs b := G b b
  mass_eq := heq
  diagonal_eq := by simp [correlation]
  mass_int := hm
  pairs_int := hd
  pairs_nonneg := Eventually.of_forall fun b => hn b b
  cap := hcap

end FiniteBorsuk.RealTransfer.System
