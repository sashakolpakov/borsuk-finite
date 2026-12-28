module

public import FiniteBorsuk.MatrixSplitModel
public import FiniteBorsuk.MatrixShiftRectangle
public import FiniteBorsuk.MatrixDirect
public import FiniteBorsuk.MatrixDirectFormula

/-!
# Completing the split-grid transfer from real transform estimates

This route uses a positive integrated Fourier kernel on every pair
of bounded marks. The arithmetic grid, domination, frequency projection
and localization are supplied by the split construction.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.Transfer FiniteBorsuk.GroupSlices
open scoped Classical ENNReal

namespace FiniteBorsuk.MatrixModel.Pivot.Mesh

open FiniteBorsuk.MatrixModel.Signed
open FiniteBorsuk.MatrixModel.Split
attribute [local instance] boolMetric stateMetric stateMeas baseMetric baseMeas

variable {u q t : ℕ}

theorem split_stage {hq : 2^u = q+1} {B : BinaryForm u t}
    (T : Presentation q t (generators hq B)) (S : SplitGrid (rows q t) (cols q t))
    (hsz : 256 * rows q t ≤ cols q t ∧ 0 < rows q t ∧ 0 < cols q t)
    (H : Slices.Control (Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))
      volume (cosine T.M S.R))
    (hcap : ∀ f : Space (rows q t) (cols q t) → ℝ, Measurable f →
      (∀ x, f x ∈ Set.Icc 0 1) →
      Slices.scorePair (Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))
        volume (cosine T.M S.R) f f = 0 →
      (∫ x, f x * Gauss.boxGaussian x ∂Gauss.uniform (Gauss.realBox (rows q t) (cols q t))) ≤
        2 * Real.exp (-(Gauss.rate * ((svCount q t : ℝ) * cols q t))) *
          ∫ x, Gauss.boxGaussian x ∂Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))
    [IsProbabilityMeasure (Gauss.uniform (Gauss.realBox (rows q t) (cols q t)))] :
    Stage q t Gauss.rate := by
  let K := Gauss.realBox (rows q t) (cols q t)
  let ρ := law (rows q t) (width (rows q t) (cols q t))
  let η := incidence T.M (width (rows q t) (cols q t)) 1
  have hpoint := (S.enc.continuous_point S.R).measurable
  let m : ProbabilityMeasure (State (rows q t) (cols q t)) :=
    ⟨(ρ.prod (Gauss.uniform K)).map (S.enc.point S.R),
      (Measure.isProbabilityMeasure_map_iff hpoint.aemeasurable).mpr inferInstance⟩
  have hπ : MeasurePreserving (S.enc.point S.R) (ρ.prod (Gauss.uniform K))
      (m : Measure (State (rows q t) (cols q t))) := ⟨hpoint,rfl⟩
  have hm := S.enc.matching S.R hsz.2.1 hsz.1 S.radius S.region ρ hπ
  have h₀ : 0 ∉ S.A.region := by
    rw [S.region, smul_zero]
    exact Gauss.realBox_nonzero _ _ hsz.2.1 hsz.2.2
  obtain ⟨hℓ,hb⟩ := application_dimensions T.bound
  let L := gridLimits T.M S.A hm (rowBox_measurable _) (rowBox_pos _) (rowBox_finite _)
    (rowLaw_eq _) (Layout.price_nonneg S.A _) (S.D.rectangles S.A S.residues)
  have hn (j r : ℕ) (i) : (rescale S.R (coding S.A).lists).vector j r i ≠ 0 :=
    smul_ne_zero S.radius.ne' ((coding S.A).nonzero h₀ j r i)
  have hs : ∀ j, generators hq B j ∈ Submodule.span ℝ (Set.range (realFamily T.M)) := by
    rw [T.span_eq]
    exact fun j => Submodule.subset_span (Set.mem_range_self j)
  refine stage_from_transform (kernel_psd hq B) (identity_span hq B) (kernel_rank hq B)
    (rescale S.R (coding S.A).lists) hn (boxWeight S.R _ _) (fun y => (boxWeight_pos S.R y).le)
    (boxWeight_grid S.R S.A) (boxScore_pos S.R m)
    (scaledArcs S.R (L.arcs T.positive hℓ T.pivots T.scale hs))
    (fun _ => minor_integrable T.positive hℓ) (major_integrable (by omega) hb)
    η ρ (Gauss.uniform K) H hπ (local_mass T.M zero_lt_one) ?_ ?_
  · apply ae_of_all
    intro a f hf hu hz
    have he : (fun x => boxWeight S.R _ _ (S.enc.point S.R (a,x))) =ᵐ[Gauss.uniform K]
        Gauss.boxGaussian := by
      filter_upwards [S.enc.point_scale S.R S.radius S.region a] with x hx
      exact congrArg gaussian hx
    have he' : (fun x => f x * boxWeight S.R _ _ (S.enc.point S.R (a,x))) =ᵐ[Gauss.uniform K]
        (fun x => f x * Gauss.boxGaussian x) := by
      filter_upwards [he] with x hx
      rw [hx]
    rw [integral_congr_ae he,integral_congr_ae he']
    exact hcap f hf hu hz
  · intro P hp hi j
    exact direct_formula S.D S.residues S.R T.M P S.radius S.region H
      (congrArg (fun ν => ν.toMeasure) hp) hi j

end FiniteBorsuk.MatrixModel.Pivot.Mesh
