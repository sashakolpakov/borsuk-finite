import FiniteBorsuk.HeightSurvival
import FiniteBorsuk.HeightFineGrid
import FiniteBorsuk.HeightIncidenceFourier

/-! The scalar Fourier replacement bound after thinning. -/
noncomputable section
open Set MeasureTheory PointCount Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Thin
open HeightArc.Smooth

variable {i : ℕ} {x y : Space} {u v : Space → ℝ}

theorem on_shell {f : Space → ℂ} (hx : x ∈ core (r i)) (hf : OnGrid (grid i x) f) :
    Incidence.Test f := by
  refine ⟨hf.measurable,hf.bounded,fun z hz => hf.zero z ?_⟩
  rw [region]
  exact fun h => hz (core_shell hx (patch_enlarged _ _ h))

theorem identify (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (hu : OnGrid (grid i x) (complexify u)) (hv : OnGrid (grid i y) (complexify v)) :
    pairing (complexify u) (complexify v) = (pairMass incidence u v : ℂ) := by
  refine (Incidence.identity (on_shell hx hu) (on_shell hy hv)).2.symm.trans ?_
  rw [pairMass,← integral_complex_ofReal]
  simp only [complexify,Complex.ofReal_mul]

theorem geom (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (ho : ⟪x,y⟫ = 0) :
    Position (s i) x y := by
  have rp := r_pos i
  exact Position.of_shell (s_pos i) (s_tiny i) ho (by linarith [hx.1]) (by linarith [hx.2])
    (by linarith [hy.1]) (by linarith [hy.2])

theorem replacement (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (ho : ⟪x,y⟫ = 0)
    {p q : Mass (i+1)} (mu : Measurable u) (mv : Measurable v)
    (hu : ∀ z, u z ∈ Icc (0:ℝ) 1) (hv : ∀ z, v z ∈ Icc (0:ℝ) 1)
    (eu : ∀ j, p.val j = ∫ z in sideBox (i+1) j, u z)
    (ev : ∀ j, q.val j = ∫ z in sideBox (i+1) j, v z) :
    pairMass incidence (averaged x p) (averaged y q) - 4000 * r (i+1) * epsilon * s i ^ 15 ≤
      pairMass incidence (actual x p u) (actual y q v) := by
  have pos := geom hx hy ho
  have lu := on_grid x p u mu hu
  have lv := on_grid y q v mv hv
  have gu := is_mean x p u eu
  have gv := is_mean y q v ev
  have au := (smooth_side pos lu lv.ball gu).1
  have av := (smooth_side pos.swap lv lu.ball gv).1
  have e := cube_smoothing pos lu lv gu gv
  rw [identify hx hy lu lv, identify hx hy au av,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at e
  have cost : lpNorm (complexify (actual x p u)) 2 volume *
      lpNorm (complexify (actual y q v)) 2 volume ≤ 4 * epsilon * s i ^ 9 := by
    nlinarith only [norm_bound x p u mu hu eu, norm_bound y q v mv hv ev,
      sq_nonneg (lpNorm (complexify (actual x p u)) 2 volume -
        lpNorm (complexify (actual y q v)) 2 volume)]
  rw [mul_assoc (1000 * _ * _)] at e
  have hp := r_pos (i+1)
  have b := e.trans (mul_le_mul_of_nonneg_left cost
    (by positivity : (0:ℝ) ≤ 1000 * r (i+1) * s i ^ 6))
  linarith only [(abs_le.mp b).1]

end FiniteBorsuk.Height.Thin
