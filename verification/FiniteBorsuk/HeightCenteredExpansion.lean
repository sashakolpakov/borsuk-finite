import FiniteBorsuk.HeightCenteredWave
import FiniteBorsuk.HeightCenteredPair

/-!
# Expanding the arithmetic and real average over integer atoms

Occupancy is the sum of indicators of the half-open cubes. After
expanding the integrals, congruence of the integer products permits
the arithmetic weight to be read at the original points.
-/

noncomputable section
open PointCount SieveData Configuration MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open RealTransfer.Arc HeightArc HeightArc.Smooth
attribute [local instance] Sieve.vectorEq

def gridCross (A B : Finset Vector9) (L i : ℕ) (o p : Tags (J^i)) (r : Center) (t : ℝ) : ℂ :=
  (∑ a ∈ sites L i o, ∑ b ∈ sites L i p,
    Sampling.wave (dot a b) (r.val:ℝ) * localIntegral
      (fun z => (occupancy A L a z : ℂ)) (fun z => (occupancy B L b z : ℂ)) t) /
         (((sites L i o).card:ℂ) * (sites L i p).card)

theorem gridCross_same (A B : Finset Vector9) (L i : ℕ) (o : Tags (J^i))
    (r : Center) (t : ℝ) : gridCross A B L i o o r t = gridSum A B L i o r t := by
  rw [gridCross,gridSum,sq]

theorem field_expansion (A B : Finset Vector9) (L : ℕ) {N : ℝ} (t : ℝ) :
    localIntegral (fun z => (field A L N 1 z : ℂ)) (fun z => (field B L N 1 z : ℂ)) t =
      ∑ x ∈ A, ∑ y ∈ B, atom L N x y t := by
  let G (x y : Vector9) := (rect L N x y).indicator (phase t)
  have hi (x y) : Integrable (G x y) :=
    (integrable_indicator_iff rect_measurable).mpr (phase_integrable _)
  have ha (x y) : atom L N x y t = ∫ p, G x y p :=
    by unfold atom G; rw [integral_indicator rect_measurable]
  simp_rw [ha]
  trans ∫ p, ∑ x ∈ A, ∑ y ∈ B, G x y p
  swap
  · rw [integral_finsetSum _ (fun x _ => integrable_finsetSum (B)
      (fun y _ => hi x y))]
    exact Finset.sum_congr rfl (fun x _ => integral_finsetSum _ (fun y _ => hi x y))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  simp only [field_sum,Nat.cast_one,div_one,Complex.ofReal_sum]
  rw [mul_assoc,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : p.1 ∈ centerCube L N x <;> by_cases hy : p.2 ∈ centerCube L N y <;>
    simp [G,rect,phase,hx,hy]

private theorem site_expansion (A B : Finset Vector9) (L : ℕ) (a b : Vector9) (t : ℝ) :
    localIntegral (fun z => (occupancy A L a z : ℂ)) (fun z => (occupancy B L b z : ℂ)) t =
      ∑ x ∈ residuePart A L a, ∑ y ∈ residuePart B L b, atom L N₄₄ x y t := by
  exact field_expansion _ _ _ _

theorem grid_continuous (A B : Finset Vector9) (L i : ℕ) (o : Tags (J^i)) (r : Center) :
    Continuous (gridSum A B L i o r) := by
  unfold gridSum
  simp_rw [site_expansion]
  exact (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => continuous_atom _ _ _ _)).div_const _

variable {L i : ℕ} {o : Tags (J^i)} {A B : Finset Vector9}

private theorem lift_character (r : Center) (hq : r.val.den ∣ L) {a b x y : Vector9}
    (hx : x ∈ residuePart A L a) (hy : y ∈ residuePart B L b) :
    Sampling.wave (dot a b) (r.val:ℝ) = Sampling.wave (dot x y) (r.val:ℝ) := by
  rw [center_wave,center_wave]
  exact ang_eq r (Int.dvd_trans (Int.natCast_dvd_natCast.mpr hq)
    ((atom_inside hx).symm.dot (atom_inside hy).symm))

private theorem regroup (hL : 0 < L) (d : M ∣ L) (ha : ∀ x ∈ A, inClass i x o)
    (f : Vector9 → ℂ) :
    (∑ a ∈ sites L i o, ∑ x ∈ residuePart A L a, f x) = ∑ x ∈ A, f x :=
  Finset.sum_fiberwise_of_maps_to (g:=Prefix.wrap 0 L)
    (fun x hx => site_mem hL d (ha x hx)) f

theorem grid_expansion {p : Tags (J^i)} (hL : 0 < L) (d : M ∣ L)
    (ha : ∀ x ∈ A, inClass i x o) (hb : ∀ y ∈ B, inClass i y p)
    (r : Center) (hq : r.val.den ∣ L) (t : ℝ) :
    gridCross A B L i o p r t =
      (∑ x ∈ A, ∑ y ∈ B, Sampling.wave (dot x y) (r.val:ℝ) * atom L N₄₄ x y t) /
        (((sites L i o).card:ℂ) * (sites L i p).card) := by
  unfold gridCross
  congr 1
  rw [← regroup hL d ha]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [site_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← regroup hL d hb]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y hy
  rw [lift_character r hq hx hy]

end FiniteBorsuk.Height.Centered
