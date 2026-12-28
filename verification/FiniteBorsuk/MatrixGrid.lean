module

public import FiniteBorsuk.MatrixArc
public import FiniteBorsuk.SamplePair

/-!
# Integer incidence and Fourier phases on a selected matrix grid

The equations are tested with integer generators, which may differ
from those used for the Euclidean embedding. The rational character
is applied to the unscaled entries, and the real phase to both matrices
divided by the lattice radius.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory UnitAddTorus
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

attribute [local instance] boolMetric

variable {k ℓ n h : ℕ} {J : Type*}

abbrev Equations (k h : ℕ) := Fin h → Matrix (Fin k) (Fin k) ℤ

def realFamily (A : Equations k h) : Fin h → Mat k k :=
  fun a => Matrix.of fun i j => (A a i j : ℝ)

/-- A block of distinct integer matrices, indexed in the same order
as the corresponding list. -/
structure Grid (k ℓ n : ℕ) where
  side : Finset ℤ
  radius : ℕ
  positive : 0 < radius
  embed : Fin n ↪ Box side k ℓ

namespace Grid

variable (G : Grid k ℓ n) (A : Equations k h)

def vector (i : Fin n) : Mat k ℓ := (G.radius : ℝ)⁻¹ • asReal (G.embed i)

def form (i j : Fin n) (a : Fin h) : ℤ :=
  ∑ r, ∑ s, A a r s * ∑ t, (G.embed i r t : ℤ) * (G.embed j s t : ℤ)

theorem cast_form (i j : Fin n) (a : Fin h) :
    (G.form A i j a : ℝ) =
      pairing (realFamily A a) (asReal (G.embed i)) (asReal (G.embed j)) := by
  simp only [form, pairing_eq, realFamily, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    asReal, Int.cast_sum, Int.cast_mul]

theorem pairing_scale (i j : Fin n) (T : Mat k k) :
    pairing T (G.vector i) (G.vector j) =
      pairing T (asReal (G.embed i)) (asReal (G.embed j)) / (G.radius : ℝ)^2 := by
  simp only [vector, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

theorem detects {B : J → Mat k k}
    (hspan : ∀ b, B b ∈ Submodule.span ℝ (Set.range (realFamily A)))
    (i j : Fin n) (hn : ¬ Forbidden B (G.vector i) (G.vector j)) :
    G.form A i j ≠ 0 := by
  intro he
  have hf : Forbidden (realFamily A) (G.vector i) (G.vector j) := by
    intro a
    rw [pairing_scale, ← cast_form, he]
    simp
  exact hn fun b => forbidden_iff_span.mp hf (B b) (hspan b)

/-- The exact real and residue phases at a pair of sample points. -/
def mixed (z : Spectrum h) (i j : Fin n) : ℂ :=
  wave (pairing (pencil (realFamily A) z.2) (G.vector i) (G.vector j)) *
    ∏ a, Sampling.wave (G.form A i j a) (z.1 a).val

private theorem wave_sum (θ : Fin h → ℝ) (i j : Fin n) :
    wave (pairing (pencil (realFamily A) θ) (asReal (G.embed i)) (asReal (G.embed j))) =
      ∏ a, Sampling.wave (G.form A i j a) (θ a) := by
  rw [pencil_pairing]
  simp_rw [← cast_form]
  unfold wave
  rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Sampling.wave, fourier_coe_apply, Complex.ofReal_one, div_one]
  push_cast
  congr 1
  ring

theorem mixed_eq (z : Spectrum h) (i j : Fin n) :
    G.mixed A z i j = wave (pairing (pencil (realFamily A) (points G.radius z))
      (asReal (G.embed i)) (asReal (G.embed j))) := by
  rw [mixed, ← wave_sum G A (fun a => ((z.1 a).val : ℝ)), ← wave_add, pairing_scale]
  congr 1
  simp only [pencil_pairing, points, RealTransfer.Arc.point, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem real_empirical (s : Finset (Fin n)) (z : Spectrum h) :
    (empirical G.embed s (pencil (realFamily A) (points G.radius z))).re =
      ((n : ℝ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ s, (G.mixed A z i j).re := by
  rw [empirical, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  simp only [Complex.re_sum, mixed_eq]

theorem torus_empirical (s : Finset (Fin n)) (θ : Fin h → ℝ) :
    empirical G.embed s (pencil (realFamily A) θ) =
      ((n : ℂ)⁻¹)^2 * Torus.exponentialSum (G.form A) s (fun i => (θ i : UnitAddCircle)) := by
  rw [empirical, Torus.exponentialSum, Finset.sum_product]
  simp_rw [wave_sum]
  rfl

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Compatibility of the zero-one marked kernel with the grid. -/
def Compatible (K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (p : Fin n → Y) : Prop :=
  ∀ (z : Spectrum h) (i j : Fin n) (b c : Bool), K z ((p i,b),(p j,c)) =
    if b = true ∧ c = true then (G.mixed A z i j).re else 0

theorem pair_eq [NeZero n]
    {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
    {p : Fin n → Y} (hK : G.Compatible A K p) (s : Finset (Fin n)) (z : Spectrum h) :
    pair K (sample p s) z = (empirical G.embed s (pencil (realFamily A) (points G.radius z))).re :=
  (pair_selected K p s z _ (hK z)).trans (G.real_empirical A s z).symm

end Grid
end FiniteBorsuk.MatrixModel.Pivot
