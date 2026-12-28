module

public import FiniteBorsuk.HurwitzFrame

/-!
# The quaternionic phase in polar coordinates
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice

abbrev Polar := S × ℝ

def polarWave (t : Arch) (x y : Polar) : ℂ :=
  phase (Arc.e.symm t) (Chart.form (realTuple (toCube (fromPolar x)))
    (realTuple (toCube (fromPolar y))))

def polarMoment (f g : Polar → ℝ) (t : Arch) : ℂ :=
  ∫ p, polarWave t p.1 p.2 * (f p.1 : ℂ) * (g p.2 : ℂ)
    ∂(polarLaw : Measure Polar).prod (polarLaw : Measure Polar)

theorem wave_continuous {X : Type*} [TopologicalSpace X]
    {a : X → ℍ} {b c : X → Tuple} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => phase (a x) (Chart.form (b x) (c x))) := by
  have hform : Continuous (fun x => Chart.form (b x) (c x)) :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp hb).star.mul ((continuous_apply k).comp hc)
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (ha.inner hform)))

theorem polarWave_continuous :
    Continuous (fun z : Arch × (Polar × Polar) => polarWave z.1 z.2.1 z.2.2) := by
  have hc := continuous_real.comp (continuous_toCube.comp continuous_fromPolar)
  exact wave_continuous (Arc.e.symm.continuous.comp continuous_fst)
    (hc.comp continuous_snd.fst) (hc.comp continuous_snd.snd)

theorem norm_polarWave (t : Arch) (x y : Polar) : ‖polarWave t x y‖ = 1 := by
  simp [polarWave,phase,Complex.norm_exp]

end FiniteBorsuk.Hurwitz.Lattice
