module

public import FiniteBorsuk.MatrixRealInversion
public import FiniteBorsuk.MatrixSplitWave
public import FiniteBorsuk.MatrixSignal

/-!
# Arithmetic projection of the marked pair integral

An exact finite character sum projects the marked integral onto a
congruence event. This leaves ordinary real Fourier inversion, with no
arithmetic parameter in its hypotheses.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Split
attribute [local instance] boolMetric stateMetric stateMeas baseMetric baseMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ h b : ℕ} {A : Domain k ℓ}
    (D : Layout k ℓ b) (hA : A.residues = D.residues) (R : ℝ)
    (M : Equations k h) (P : ProbabilityMeasure (Marked k ℓ))

def sectionMark : Mark (Base k b) (Space k ℓ) where
  eval z := density P ((D.encoder hA).point R z)
  measurable := (density_measurable P).comp ((D.encoder hA).continuous_point R).measurable
  bounds _ := density_bounds P _

private theorem sum_re {I : Type*} [Fintype I] (u : ℝ) (z : ℂ) (f : I → ℂ)
    (E : Prop) [Decidable E] (n : ℝ) (he : (∑ i, f i) = if E then (n:ℂ) else 0) :
    ∑ i, u * (z * f i).re = if E then n * (u * z.re) else 0 := by
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, he]
  by_cases h : E <;> simp [h]
  ring

local notation "σ₀" => Gauss.uniform (Gauss.realBox k ℓ)

variable (hR : 0 < R) (he : ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ)

include hR he in
theorem signal_projection (j : ℕ) (β : Fin h → ℝ)
    (a : Base k b × Base k b) :
    ∀ᵐ p ∂(Gauss.uniform (Gauss.realBox k ℓ)).prod (Gauss.uniform (Gauss.realBox k ℓ)),
      (∑ i : Fin h → ZMod j.factorial, pullSignal M (D.encoder hA) R P
        (Characters.embed j.factorial i, β) (a,p)) =
      if a ∈ testPairs M b j then
        (j.factorial : ℝ)^h * Slices.term (sectionMark D hA R P)
          (sectionMark D hA R P) (cosine M R β) a p else 0 := by
  filter_upwards [
    Measure.quasiMeasurePreserving_fst.ae ((D.encoder hA).observe_point R hR he 0 a.1),
    Measure.quasiMeasurePreserving_snd.ae ((D.encoder hA).observe_point R hR he 0 a.2)]
    with p hx hy
  have fx : realMatrix ((D.encoder hA).point R (a.1,p.1)) =
      Coding.matrix (R⁻¹ • p.1) := congrArg (fun z : Observation k ℓ => Coding.matrix z.1) hx
  have fy : realMatrix ((D.encoder hA).point R (a.2,p.2)) =
      Coding.matrix (R⁻¹ • p.2) := congrArg (fun z : Observation k ℓ => Coding.matrix z.1) hy
  simp only [pullSignal,signal,kernelWave,realWave,fx,fy,Slices.term,sectionMark,cosine]
  apply sum_re
  push_cast
  exact D.phase_sum hA R M j a.1 a.2 p.1 p.2

variable [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox k ℓ))]

include hR he in
theorem pair_projection
    (hp : (P.map Prod.fst : Measure (State k ℓ)) =
      ((law k b).prod σ₀).map ((D.encoder hA).point R))
    (j : ℕ) (β : Fin h → ℝ) :
    (∑ i : Fin h → ZMod j.factorial, pair (kernel M ℓ) P (Characters.embed j.factorial i,β)) =
      (j.factorial:ℝ)^h * ∫ a in testPairs M b j, ∫ p,
        Slices.term (sectionMark D hA R P) (sectionMark D hA R P) (cosine M R β) a p
        ∂(σ₀).prod σ₀ ∂(law k b).prod (law k b) := by
  let f (i : Fin h → ZMod j.factorial) := pullSignal M (D.encoder hA) R P
    (Characters.embed j.factorial i,β)
  have hi (i) : Integrable (f i) (((law k b).prod (law k b)).prod ((σ₀).prod σ₀)) :=
    pullSignal_integrable M (D.encoder hA) R (law k b) σ₀ P _
  have hf (i) : pair (kernel M ℓ) P (Characters.embed j.factorial i,β) =
       ∫ a, ∫ p, f i (a,p) ∂(σ₀).prod σ₀ ∂(law k b).prod (law k b) :=
    pair_signal M (D.encoder hA) R (law k b) σ₀ P hp _
  simp_rw [hf]
  rw [← integral_finsetSum _ (fun i _ => (hi i).integral_prod_left),
    ← integral_indicator (testPairs_measurable M b j), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hi' (i) : Integrable (fun p => f i (a,p)) ((σ₀).prod σ₀) :=
    Integrable.of_bound ((pullSignal_measurable M (D.encoder hA) R P _).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => pullSignal_bound M (D.encoder hA) R P _ (a,p))
  dsimp only
  rw [← integral_finsetSum _ (fun i _ => hi' i)]
  refine (integral_congr_ae (signal_projection D hA R M P hR he j β a)).trans ?_
  by_cases ha : a ∈ testPairs M b j <;> simp [ha,integral_const_mul]

include hR he in
theorem split_formula (κ : Measure (Space k ℓ × Space k ℓ)) [IsProbabilityMeasure κ]
    {c : ℝ} (hc : 0 < c) (H : Slices.Inversion σ₀ κ volume (cosine M R) c)
    (hp : (P.map Prod.fst : Measure (State k ℓ)) =
      ((law k b).prod σ₀).map ((D.encoder hA).point R))
    (hi : Integrable (pair (kernel M ℓ) P) (spectral h)) (j : ℕ) :
    (∫ a, ∫ p, density P ((D.encoder hA).point R (a.1,p.1)) *
      density P ((D.encoder hA).point R (a.2,p.2)) ∂κ
        ∂coupling (law k b) (incidence M b c j)) =
      ∫ z, (cutoff h j).indicator (pair (kernel M ℓ) P) z ∂spectral h := by
  rw [Characters.spectral_sum j _ hi, incidence_integral _ _ hc]
  simp_rw [pair_projection D hA R M P hR he hp j]
  rw [integral_const_mul, real_restrict (sectionMark D hA R P) M H j]
  rfl

end FiniteBorsuk.MatrixModel.Pivot.Mesh
