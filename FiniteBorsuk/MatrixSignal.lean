module

public import FiniteBorsuk.MatrixEncoder

/-!
# Pulling the marked matrix pair integral back to the two factors

Each mark contributes its Radon--Nikodym density against the common
first marginal. Reordering two independent samples then leaves the
real integral inside the integral over the two group parameters.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

attribute [local instance] boolMetric residueTopology residueDiscrete stateMetric stateMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨(j.factorial_pos).ne'⟩

variable {k ℓ h : ℕ} (M : Equations k h)

section Signal

variable (P : ProbabilityMeasure (Marked k ℓ))

def signal (z : Spectrum h) (p : State k ℓ × State k ℓ) : ℝ :=
  density P p.1 * density P p.2 * (kernelWave M z p).re

theorem signal_joint : Measurable (Function.uncurry (signal M P)) :=
  (((density_measurable P).comp measurable_snd.fst).mul
    ((density_measurable P).comp measurable_snd.snd)).mul
    (Complex.continuous_re.measurable.comp (kernelWave_measurable M))

theorem signal_measurable (z : Spectrum h) : Measurable (signal M P z) :=
  (signal_joint M P).comp (measurable_const.prodMk measurable_id)

theorem signal_bound (z : Spectrum h) (p : State k ℓ × State k ℓ) :
    ‖signal M P z p‖ ≤ 1 := by
  have hd (x : State k ℓ) : ‖density P x‖ ≤ 1 :=
    (Real.norm_of_nonneg (density_bounds P x).1).trans_le (density_bounds P x).2
  rw [signal, norm_mul, norm_mul, Real.norm_eq_abs (kernelWave M z p).re]
  exact (mul_le_of_le_one_right (by positivity)
    ((Complex.abs_re_le_norm _).trans (kernelWave_norm M z p).le)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hd _)).trans (hd _))

private theorem selected_density {Y : Type*} [MeasurableSpace Y]
    (Q : ProbabilityMeasure (Y × Bool)) :
    (Q.map Prod.fst : Measure Y).withDensity (fun y => ENNReal.ofReal (density Q y)) =
      selected Q := by
  refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le (selected_le Q)))
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le (selected_le Q)] with y hy
  have hb := ENNReal.toReal_mono ENNReal.one_ne_top (show _ ≤ (1 : ENNReal) from hy)
  rw [ENNReal.toReal_one] at hb
  rw [density, min_eq_left hb, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hy

theorem integral_signal (z : Spectrum h) :
    pair (kernel M ℓ) P z =
      ∫ p, signal M P z p ∂(P.map Prod.fst : Measure (State k ℓ)).prod
        (P.map Prod.fst : Measure (State k ℓ)) := by
  let B := {x : Marked k ℓ | x.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have hp : MeasurePreserving Prod.fst ((P : Measure (Marked k ℓ)).restrict B)
      (selected P) := ⟨measurable_fst, rfl⟩
  have hpp := hp.prod hp
  rw [Measure.prod_restrict] at hpp
  have hm : Measurable fun p : State k ℓ × State k ℓ => (kernelWave M z p).re :=
    Complex.continuous_re.measurable.comp (kernelWave_continuous M z).measurable
  calc
    pair (kernel M ℓ) P z =
        ∫ p, (kernelWave M z p).re ∂(selected P).prod (selected P) := by
      rw [← hpp.map_eq, integral_map hpp.measurable.aemeasurable hm.aestronglyMeasurable,
        ← integral_indicator (hb.prod hb)]
      unfold pair
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      rw [Set.indicator_apply]
      rfl
    _ = _ := by
      let f (x : State k ℓ) := ENNReal.ofReal (density P x)
      have hf : Measurable f := ENNReal.measurable_ofReal.comp (density_measurable P)
      have hff : Measurable (fun p : State k ℓ × State k ℓ => f p.1 * f p.2) :=
        (hf.comp measurable_fst).mul (hf.comp measurable_snd)
      rw [← selected_density P, prod_withDensity hf hf,
        integral_withDensity_eq_integral_toReal_smul hff
          (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (density_bounds P _).1,
        smul_eq_mul, signal]

end Signal

private theorem reorder {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun w : (X × X) × Y × Y => ((w.1.1,w.2.1),(w.1.2,w.2.2)))
      ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have hs : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have ht : MeasurePreserving (fun x : (X × X) × Y => ((x.1.1,x.2),x.1.2))
      ((μ.prod μ).prod ν) ((μ.prod ν).prod μ) :=
    ((measurePreserving_prodAssoc μ ν μ).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod hs).comp (measurePreserving_prodAssoc μ μ ν))
  exact (measurePreserving_prodAssoc (μ.prod ν) μ ν).comp
    ((ht.prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc (μ.prod μ) ν ν).symm MeasurableEquiv.prodAssoc))

variable {G : Type*} [MeasurableSpace G] [Group G] [MetricSpace G]
  [BorelSpace G] {A : Domain k ℓ} (D : Encoder A G) (R : ℝ)

section Pullback

variable (P : ProbabilityMeasure (Marked k ℓ))

def pullSignal (z : Spectrum h) (w : (G × G) × Space k ℓ × Space k ℓ) : ℝ :=
  signal M P z (D.point R (w.1.1,w.2.1), D.point R (w.1.2,w.2.2))

theorem pullSignal_joint : Measurable (Function.uncurry (pullSignal M D R P)) := by
  have hd := (D.continuous_point R).measurable
  exact (signal_joint M P).comp (measurable_fst.prodMk
    ((hd.comp (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)).prodMk
      (hd.comp (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd))))

theorem pullSignal_measurable (z : Spectrum h) : Measurable (pullSignal M D R P z) := by
  have hd := (D.continuous_point R).measurable
  exact (signal_measurable M P z).comp
    ((hd.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (hd.comp (measurable_fst.snd.prodMk measurable_snd.snd)))

omit [MeasurableSpace G] [BorelSpace G] in
theorem pullSignal_bound (z : Spectrum h) (w : (G × G) × Space k ℓ × Space k ℓ) :
    ‖pullSignal M D R P z w‖ ≤ 1 :=
  signal_bound M P z _

end Pullback

theorem pullSignal_integrable (ρ : Measure G) [IsProbabilityMeasure ρ]
    (σ : Measure (Space k ℓ)) [IsProbabilityMeasure σ] (P : ProbabilityMeasure (Marked k ℓ))
    (z : Spectrum h) :
    Integrable (pullSignal M D R P z) ((ρ.prod ρ).prod (σ.prod σ)) :=
  Integrable.of_bound (pullSignal_measurable M D R P z).aestronglyMeasurable 1
    (Eventually.of_forall (pullSignal_bound M D R P z))

theorem pair_signal (ρ : Measure G) [IsProbabilityMeasure ρ]
    (σ : Measure (Space k ℓ)) [IsProbabilityMeasure σ] (P : ProbabilityMeasure (Marked k ℓ))
    (hp : (P.map Prod.fst : Measure (State k ℓ)) = (ρ.prod σ).map (D.point R))
    (z : Spectrum h) :
    pair (kernel M ℓ) P z =
      ∫ a, ∫ p, density P (D.point R (a.1,p.1)) * density P (D.point R (a.2,p.2)) *
        (kernelWave M z (D.point R (a.1,p.1), D.point R (a.2,p.2))).re
        ∂σ.prod σ ∂ρ.prod ρ := by
  have h : MeasurePreserving (D.point R) (ρ.prod σ) (P.map Prod.fst : Measure (State k ℓ)) :=
    ⟨(D.continuous_point R).measurable, hp.symm⟩
  have h' := (h.prod h).comp (reorder ρ σ)
  rw [integral_signal, ← h'.map_eq, integral_map h'.measurable.aemeasurable
    (signal_measurable M P z).aestronglyMeasurable]
  exact integral_prod (pullSignal M D R P z) (pullSignal_integrable M D R ρ σ P z)

end FiniteBorsuk.MatrixModel.Pivot.Mesh
