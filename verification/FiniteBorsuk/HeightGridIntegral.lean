import FiniteBorsuk.HeightCenteredWave
import FiniteBorsuk.HeightSurvival
import FiniteBorsuk.HeightIncidenceSlices
import FiniteBorsuk.HeightArcCubes

/-!
Real inversion at a fixed rational center, using the very same
incidence measure as the principal lower bound.
-/
noncomputable section
open PointCount SieveData Scales Configuration MeasureTheory Set Metric
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
open RealTransfer.Arc HeightArc.Smooth

def contact (A B : Finset Vector9) (L : ℕ) (a b : Vector9) :=
  pairMass incidence (occupancy A L a) (occupancy B L b)

def contribution (A B : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) (r : Center) :=
  (∑ a ∈ sites L i t, ∑ b ∈ sites L i t,
    Sampling.wave (dot a b) (r.val:ℝ) * (contact A B L a b : ℂ)) /
      ((sites L i t).card:ℂ)^2

variable {i L : ℕ} {x y : Space} {t : Tags (J^i)} {C : List Vector9}

theorem occupancy_ball (hi : i < 16) (hL : 0 < L) (hl : L ≤ M*T₄₄)
    (C : List Vector9) (t : Tags (J^i)) (x : Space) (a : Vector9) :
    BallWeight x (s i) (fun z => (occupancy (nearby C i t x).toFinset L a z : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (field_measurable _ _ _ _),⟨1,fun z => ?_⟩,fun z hz => ?_⟩
  · rw [occupancy_exact hL]
    split <;> simp
  rw [Complex.ofReal_eq_zero,occupancy_exact hL,if_neg]
  rintro ⟨v,hv,_,hc⟩
  apply hz
  rw [radius,show (101/100:ℝ) = 1.01 by norm_num]
  exact cube_nearby hi hl (List.mem_toFinset.mp hv) hc

theorem ball_test {f : Space → ℂ} (h : BallWeight x (s i) f) (hx : x ∈ core (r i)) :
    Incidence.Test f := by
  refine ⟨h.measurable,h.bounded,fun z hz => h.zero z ?_⟩
  rw [radius,show (101/100:ℝ) = 1.01 by norm_num]
  exact fun hm => hz (core_shell hx hm)

theorem character_integral {A B : Finset Vector9} (L : ℕ)
    (f : ∀ a, Incidence.Test (fun z => (occupancy A L a z : ℂ)))
    (g : ∀ b, Incidence.Test (fun z => (occupancy B L b z : ℂ)))
    (r : Center) (a b : Vector9) :
    let F := fun w => Sampling.wave (dot a b) (r.val:ℝ) * localIntegral
      (fun z => (occupancy A L a z : ℂ)) (fun z => (occupancy B L b z : ℂ)) w
    Integrable F ∧
      (∫ w, F w) = Sampling.wave (dot a b) (r.val:ℝ) * (contact A B L a b : ℂ) := by
  obtain ⟨fi,fe⟩ := Incidence.identity (f a) (g b)
  refine ⟨fi.const_mul _,?_⟩
  dsimp only
  rw [integral_const_mul,contact,pairMass,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  exact congrArg (_ * ·) fe.symm

theorem grid_integral {A B : Finset Vector9} (L : ℕ)
    (f : ∀ a, Incidence.Test (fun z => (occupancy A L a z : ℂ)))
    (g : ∀ b, Incidence.Test (fun z => (occupancy B L b z : ℂ)))
    (t : Tags (J^i)) (r : Center) :
    Integrable (Centered.gridSum A B L i t r) ∧
      (∫ w, Centered.gridSum A B L i t r w) = contribution A B L i t r := by
  have h := character_integral L f g r
  have int := fun a => integrable_finsetSum (sites L i t) (fun b _ => (h a b).1)
  constructor
  · exact (integrable_finsetSum (sites L i t) (fun a _ => int a)).div_const _
  unfold Centered.gridSum contribution
  rw [integral_div,integral_finsetSum _ (fun a _ => int a)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => (h a b).1)]
  exact Finset.sum_congr rfl fun b _ => (h a b).2

theorem grouped (A B : Finset Vector9) (L : ℕ) (t : Tags (J^i)) (G : Finset Center) :
    (∑ r ∈ G, contribution A B L i t r) =
      (∑ a ∈ sites L i t, ∑ b ∈ sites L i t,
        (∑ r ∈ G, Sampling.wave (dot a b) (r.val:ℝ)) * (contact A B L a b : ℂ)) /
      ((sites L i t).card:ℂ)^2 := by
  unfold contribution
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

end FiniteBorsuk.Height
