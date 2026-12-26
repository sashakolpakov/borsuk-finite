module

public import FiniteBorsuk.HurwitzNeighborhood
public import FiniteBorsuk.HurwitzRiemann

/-!
# From the profinite parameter group to the actual grid

The coordinate in the arithmetic compactification is a p-adic integer.
We construct it from the compatible chart values and identify every
finite observation with the image of the appropriate quotient.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local

open Filter Topology
open FiniteBorsuk.RealTransfer (primesThrough)
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open FiniteBorsuk.Hurwitz.Lattice
open scoped Quaternion Classical
attribute [local instance] primeFact residueTopology residueDiscrete

namespace IntegralFrame

variable {p : ℕ} [Fact p.Prime] (A : IntegralFrame p)

def read (j : ℕ) (x : A.Fiber j) (i : Axis) : ZMod (p^j) :=
  Quaternion.equivTuple _ (point (Heis.equiv x) i.1) i.2

theorem point_trunc {k j : ℕ} (hk : k ≤ j) (x : A.Fiber j) :
    quatMap (cast p hk) ∘ point (Heis.equiv x) = point (Heis.equiv (A.trunc hk x)) := by
  change quatMap (cast p hk) ∘ Y _ _ x.z.val x.t x.r.val =
      Y _ _ (A.trunc hk x).z.val (A.trunc hk x).t (A.trunc hk x).r.val
  rw [quatMap_Y, cast_comp, cast_comp, trunc, Heis.reduceTo_z, Heis.reduceTo_t, Heis.reduceTo_r]

theorem read_trunc {k j : ℕ} (hk : k ≤ j) (x : A.Fiber j) (i : Axis) :
    cast p hk (A.read j x i) = A.read k (A.trunc hk x) i := by
  unfold read
  rw [← A.point_trunc hk]
  rcases i with ⟨m,l⟩
  fin_cases l <;> rfl

private theorem continuous_digit {p : ℕ} [Fact p.Prime] (j : ℕ) :
    Continuous (PadicInt.toZModPow j : ℤ_[p] → ZMod (p ^ j)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (continuousAt_const (y := PadicInt.toZModPow j x)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p : ℝ) ^ (-(j : ℤ)) by positivity)]
    with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

theorem exists_coord (x : A.compatible) (i : Axis) :
    ∃ z : ℤ_[p], ∀ j, PadicInt.toZModPow j z = A.read j (A.proj j x) i := by
  let T (j : ℕ) := {z : ℤ_[p] | PadicInt.toZModPow j z = A.read j (A.proj j x) i}
  have hdec (j : ℕ) : T (j+1) ⊆ T j := by
    intro z hz
    change PadicInt.toZModPow (j+1) z = _ at hz
    change PadicInt.toZModPow j z = A.read j (x.val j) i
    rw [← cast_adic (Nat.le_succ j), hz, A.read_trunc]
    exact congrArg (fun w => A.read j w i) (x.prop _ _ _)
  have hne (j : ℕ) : (T j).Nonempty :=
    ZMod.ringHom_surjective (PadicInt.toZModPow j) (A.read j (A.proj j x) i)
  have hc (j : ℕ) : IsClosed (T j) := isClosed_eq (continuous_digit j) continuous_const
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hdec hne (hc _).isCompact hc
  exact ⟨z, Set.mem_iInter.mp hz⟩

def coord (x : A.compatible) (i : Axis) : ℤ_[p] := (A.exists_coord x i).choose

theorem coord_digit (x : A.compatible) (i : Axis) (j : ℕ) :
    PadicInt.toZModPow j (A.coord x i) = A.read j (A.proj j x) i :=
  (A.exists_coord x i).choose_spec j

theorem continuous_coord (i : Axis) : Continuous (fun x => A.coord x i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := PadicInt.exists_pow_neg_lt p hε
  have he : ∀ᶠ y in 𝓝 x, A.proj j y = A.proj j x :=
    (A.proj_continuous j).continuousAt ((isOpen_discrete {A.proj j x}).mem_nhds (Set.mem_singleton _))
  filter_upwards [he] with y hy
  apply lt_of_le_of_lt _ hj
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, A.coord_digit, A.coord_digit, hy, sub_self]

end IntegralFrame

namespace System
variable (A : System)

def arithmetic (x : A.Base) : Arithmetic := fun i p => (A p).coord (x p) i

theorem continuous_arithmetic : Continuous A.arithmetic :=
  continuous_pi fun i => continuous_pi fun p =>
    ((A p).continuous_coord i).comp (continuous_apply p)

def encode (j : ℕ) (x : A.Residues (primesThrough j) j) : Digits j :=
  fun i p => (A p.val).read j (x p) i

theorem digits_eq (j : ℕ) (x : A.Base) :
    digits j (A.arithmetic x) = A.encode j (A.projection (primesThrough j) j x) :=
  funext fun i => funext fun p => (A p.val).coord_digit (x p.val) i j

def cylinders : Cylinders where
  residues j := Finset.univ.image (A.encode j)
  nonempty _ := Finset.univ_nonempty.image _

end System
end FiniteBorsuk.Hurwitz.Chart.Local
