module

public import FiniteBorsuk.HurwitzTail

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Lattice.SectionIntegral

open FiniteBorsuk.Hurwitz.Lattice.Frame

open MeasureTheory Filter Topology Set Metric
open FiniteBorsuk.RealTransfer.System (radii radii_ae radiusMass radiusMass_pos integral_radii)
open scoped Classical Quaternion NNReal

/-! Variables in the linear splitting of the second endpoint. -/

abbrev Params := ℝ × Frame.symplectic × Tail

def law : Measure Params :=
  (radii 19 : Measure ℝ).prod (Frame.law.prod tailLaw)

instance : IsFiniteMeasure law := by unfold law; infer_instance

def sectionValue (F G : E → ℝ) (p : Params) (z : Arch) : ℂ :=
  annulus.indicator (fun x =>
    (↑(F (rotate p.2.1 (p.1 • (axis 0).val)) * G (rotate p.2.1 x)) : ℂ)) (join z p.2.2)

def vol : ℝ := (volume : Measure E).real annulus

theorem vol_pos : 0 < vol := ENNReal.toReal_pos annulus_pos annulus_fin

end FiniteBorsuk.Hurwitz.Lattice.SectionIntegral
