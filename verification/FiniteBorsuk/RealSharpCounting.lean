module

public import FiniteBorsuk.RealSharpLists
public import FiniteBorsuk.RealSharpLevels

/-!
# Testing a lattice list by real position and finitely many digits

The CRT here identifies a prescribed observation with a translated mesh
of step M. Reindexing the empirical integral as a sum over the lattice
makes the normalization explicit.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory FiniteBorsuk.Transfer
open scoped Classical
namespace FiniteBorsuk.RealSharp.System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  residueTopology residueDiscrete digitsMetric digitsOpen

def record (s : ℕ) (v : Fin d → ℤ) : Digits s := digits s (fun i => (v i : ScalarRing))

theorem record_eq (s : ℕ) (v w : Fin d → ℤ) :
    record s v = record s w ↔ ∀ i, (modulus s : ℤ) ∣ v i - w i := by
  have eval (a : Fin d → ℤ) (i : Fin d) (p : primesThrough s) :
      record s a i p = (a i : ZMod (p.val.val ^ s)) := by
    simp only [record, digits, Pi.intCast_apply, map_intCast]
  constructor
  · intro h i
    rw [modulus, Finset.prod_natCast]
    apply Finset.prod_dvd_of_coprime
    · intro p _ r _ hpr
      exact ((Nat.coprime_primes p.val.prop r.val.prop).mpr
        (fun he => hpr (Subtype.ext (Subtype.ext he)))).pow _ _ |>.isCoprime
    · intro p _
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ← eval, ← eval, h]
  · intro h
    funext i p
    rw [eval, eval, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    apply dvd_trans _ (h i)
    exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ p))

theorem record_surjective (s : ℕ) : Function.Surjective (record s) := by
  intro t
  let m (p : Nat.Primes) := p.val ^ s
  let u (i : Fin d) (p : Nat.Primes) :=
    if h : p ∈ primesThrough s then (t i ⟨p,h⟩).val else 0
  have hp : Set.Pairwise (primesThrough s : Set Nat.Primes) (fun p q => (m p).Coprime (m q)) := by
    intro p _ q _ hne
    exact ((Nat.coprime_primes p.prop q.prop).mpr (fun h => hne (Subtype.ext h))).pow _ _
  let a (i : Fin d) := Nat.chineseRemainderOfFinset (u i) m (primesThrough s) (fun p _ => pow_ne_zero s p.prop.ne_zero) hp
  refine ⟨fun i => ((a i).val : ℤ), ?_⟩
  funext i p
  simp only [record, digits, Pi.intCast_apply, map_natCast, Int.cast_natCast]
  have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((a i).prop p.val p.prop)
  rw [show ((a i).val : ZMod (p.val.val ^ s)) = (u i p.val : ZMod (p.val.val ^ s)) from hv]
  simp only [u, dite_eq_left p.prop, ZMod.natCast_zmod_val]

def toCube (x : Fin d → ℝ) : Cube := fun i => Set.projIcc (-1) 1 (by norm_num) (x i)

theorem continuous_toCube : Continuous toCube :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

abbrev InBox (j r : ℕ) := Fin d → ↥(interval j r)

def raw {j r : ℕ} (x : InBox j r) : Fin d → ℤ := fun i => (x i).val

def meshPoint {j r : ℕ} (x : InBox j r) : Fin d → ℝ :=
  fun i => ((x i : ℤ) : ℝ) / radius j r

def test {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ) (t : Digits s)
    (x : Fin d → ℝ) := f (toCube x, t)

theorem continuous_test {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ)
    (t : Digits s) : Continuous (test f t) :=
  f.continuous.comp (continuous_toCube.prodMk continuous_const)

theorem uniform_sum {n : ℕ} (f : Fin n → ℝ) :
    (∫ i, f i ∂uniformOn Set.univ) = (∑ i, f i) / n := by
  have he : (uniformOn Set.univ : Measure (Fin n)) = (n : ENNReal)⁻¹ • Measure.count := by
    ext s _
    rw [uniformOn_univ, Fintype.card_fin, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [he, integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

variable (A : System d)

theorem test_point {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ)
    (j r : ℕ) (i : Fin ((A.lattice j r).card - 1 + 1)) :
    f (observe s (A.lists.point j r i)) =
      test f (record s (raw (A.grid j r i))) (meshPoint (A.grid j r i)) := by
  apply congrArg f
  refine Prod.ext ?_ rfl
  change A.realBox j r i = toCube (meshPoint (A.grid j r i))
  funext l
  exact (Set.projIcc_of_mem (by norm_num) (A.realBox j r i l).prop).symm

theorem empirical {s : ℕ} (f : BoundedContinuousFunction (Cube × Digits s) ℝ)
    (j r : ℕ) :
    (∫ y, f y ∂((fullList A.lists j r).map (observe s) : Measure (Cube × Digits s))) =
    (∑ x ∈ A.lattice j r, test f (record s (raw x)) (meshPoint x)) / (A.lattice j r).card := by
  rw [fullList, projection]
  change (∫ y, f y ∂(((uniformOn Set.univ).map (A.lists.point j r)).map (observe s))) = _
  rw [integral_map (continuous_observe s).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map (f := fun y : Ambient => f (observe s y)) (measurable_of_finite (A.lists.point j r)).aemeasurable
      (f.continuous.comp (continuous_observe s)).aestronglyMeasurable, uniform_sum]
  congr 1
  · refine (Fintype.sum_equiv (A.indexEquiv j r) _
      (fun x => test f (record s (raw x.val)) (meshPoint x.val)) (A.test_point f j r)).trans ?_
    exact Finset.sum_coe_sort (A.lattice j r) (fun x => test f (record s (raw x)) (meshPoint x))
  · exact congrArg Nat.cast (Nat.sub_add_cancel (A.lattice_pos j r))

end FiniteBorsuk.RealSharp.System
