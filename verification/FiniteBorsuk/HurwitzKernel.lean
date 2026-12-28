module

public import FiniteBorsuk.HurwitzRiemann

/-!
# The compact quaternionic kernel

At a rational frequency of order q, any lifts of the digits at level q
can be used to compute the arithmetic character. On the lists this gives
the undivided integer phase. The real phase uses the scaled shell point.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology WithLp
open FiniteBorsuk.Transfer FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (radius radius_tendsto residueTopology residueDiscrete)
open scoped Classical Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact boolMetric residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric

abbrev Tuple := Fin 5 → ℍ

def integralTuple (x : Axis → ℤ) : Tuple := fun i => Arc.e.symm (Arc.shift (fun k => x (i,k)))

def realTuple (x : Cube) : Tuple :=
  fun i => Arc.e.symm (toLp 2 (fun k => (x (i,k)).val))

def lift (q : ℕ) (t : Digits q) : Axis → ℤ := (record_surjective q t).choose

lemma record_lift (q : ℕ) (t : Digits q) : record q (lift q t) = t :=
  (record_surjective q t).choose_spec

lemma integral_form (x y : Axis → ℤ) :
    Chart.form (integralTuple x) (integralTuple y) ∈ L :=
  L.sum_mem fun _ _ => L.mul_mem (Arc.star_L (Arc.shift_mem _)) (Arc.shift_mem _)

lemma form_smul_left (c : ℝ) (x y : Tuple) :
    Chart.form (c • x) y = c • Chart.form x y := by
  simp only [Chart.form, Pi.smul_apply, Quaternion.star_smul, smul_mul_assoc, Finset.smul_sum]

lemma form_smul_right (c : ℝ) (x y : Tuple) :
    Chart.form x (c • y) = c • Chart.form x y := by
  simp only [Chart.form, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

lemma congruent_tuple {q : ℕ} {x y : Axis → ℤ} (h : record q x = record q y) :
    ∃ d, integralTuple x =
      integralTuple y + (System.modulus q:ℝ) • integralTuple d := by
  choose d hd using (record_eq q x y).mp h
  refine ⟨d,?_⟩
  ext i
  all_goals
    simp only [integralTuple, Pi.add_apply, Pi.smul_apply, Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  · change (x (i,0):ℝ) = y (i,0) + (System.modulus q:ℝ) * d (i,0)
    exact_mod_cast (sub_eq_iff_eq_add'.mp (hd (i,0)))
  · change (x (i,1):ℝ) = y (i,1) + (System.modulus q:ℝ) * d (i,1)
    exact_mod_cast (sub_eq_iff_eq_add'.mp (hd (i,1)))
  · change (x (i,2):ℝ) = y (i,2) + (System.modulus q:ℝ) * d (i,2)
    exact_mod_cast (sub_eq_iff_eq_add'.mp (hd (i,2)))
  · change (x (i,3):ℝ) = y (i,3) + (System.modulus q:ℝ) * d (i,3)
    exact_mod_cast (sub_eq_iff_eq_add'.mp (hd (i,3)))

lemma congruent_form {q : ℕ} {x x' y y' : Axis → ℤ}
    (hx : record q x = record q x') (hy : record q y = record q y') :
    ∃ u ∈ L, Chart.form (integralTuple x) (integralTuple y) =
      Chart.form (integralTuple x') (integralTuple y') + (System.modulus q:ℝ) • u := by
  obtain ⟨a,ha⟩ := congruent_tuple hx
  obtain ⟨b,hb⟩ := congruent_tuple hy
  refine ⟨_,L.add_mem (integral_form a y) (integral_form x' b),?_⟩
  rw [ha,Chart.form_add_left,form_smul_left,hb,Chart.form_add_right,form_smul_right,smul_add]
  abel

def phase (θ w : ℍ) : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ⟪θ,w⟫)

lemma phase_integral {θ u : ℍ} (hθ : θ ∈ L) (hu : u ∈ L) : phase θ u = 1 := by
  have hi : ⟪θ,u⟫ = ((Arc.index (θ * star u) 0 : ℤ) : ℝ) := by
    rw [Quaternion.inner_def,Arc.index_cast (L.mul_mem hθ (Arc.star_L hu))]
    rfl
  rw [phase,hi,Complex.ofReal_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

def precision (i : Frequency) := addOrderOf i.val

lemma clears (i : Frequency) :
    (System.modulus (precision i):ℝ) • Arc.α i ∈ L := by
  rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,← order_dvd_iff]
  have he : order (Arc.α i) = precision i := congrArg addOrderOf (frequencies_residue i)
  rw [he]
  exact System.dvd_modulus i.finite

lemma phase_congruent (i : Frequency) {x x' y y' : Axis → ℤ}
    (hx : record (precision i) x = record (precision i) x')
    (hy : record (precision i) y = record (precision i) y') :
    phase (Arc.α i) (Chart.form (integralTuple x) (integralTuple y)) =
      phase (Arc.α i) (Chart.form (integralTuple x') (integralTuple y')) := by
  obtain ⟨u,hu,he⟩ := congruent_form hx hy
  rw [he,phase,inner_add_right,real_inner_smul_right, ← real_inner_smul_left,
    Complex.ofReal_add,mul_add,Complex.exp_add,← phase,← phase,phase_integral (clears i) hu,mul_one]

def finiteTuple (i : Frequency) (x : Ambient) : Tuple :=
  integralTuple (lift (precision i) (digits (precision i) x.2))

def entry (z : Frequency × Arch) (u v : Ambient × Bool) : ℝ :=
  if u.2 = true ∧ v.2 = true then
    (phase (Arc.α z.1) (Chart.form (finiteTuple z.1 u.1) (finiteTuple z.1 v.1)) *
      phase (Arc.e.symm z.2) (Chart.form (realTuple u.1.1) (realTuple v.1.1))).re
  else 0

lemma continuous_real : Continuous realTuple := by
  refine continuous_pi fun i => Arc.e.symm.continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_)
  exact continuous_pi fun k => continuous_subtype_val.comp (continuous_apply (i,k))

lemma continuous_finite (i : Frequency) : Continuous (finiteTuple i) := by
  exact (continuous_of_discreteTopology (f := fun t => integralTuple (lift (precision i) t))).comp
    (continuous_observe (precision i)).snd

lemma continuous_entry {X : Type*} [TopologicalSpace X] (i : Frequency)
    {t : X → Arch} {u v : X → Ambient × Bool}
    (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => entry (i,t x) (u x) (v x)) := by
  let marked (b : Bool × Bool) : ℝ := if b.1 = true ∧ b.2 = true then 1 else 0
  have hm : Continuous (fun x => marked ((u x).2,(v x).2)) :=
    (continuous_of_discreteTopology (f := marked)).comp (hu.snd.prodMk hv.snd)
  have hp {a : X → ℍ} {b c : X → Tuple} (ha : Continuous a)
      (hb : Continuous b) (hc : Continuous c) :
      Continuous (fun x => phase (a x) (Chart.form (b x) (c x))) := by
    have hform : Continuous (fun x => Chart.form (b x) (c x)) :=
      continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp hb).star.mul ((continuous_apply k).comp hc)
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (ha.inner hform)))
  have har := hp (continuous_const (y := Arc.α i))
    ((continuous_finite i).comp hu.fst) ((continuous_finite i).comp hv.fst)
  have hre := hp (Arc.e.symm.continuous.comp ht)
    (continuous_real.comp hu.fst.fst) (continuous_real.comp hv.fst.fst)
  apply (hm.mul (Complex.continuous_re.comp (har.mul hre))).congr
  intro x
  simp only [entry, marked, Pi.mul_apply, Function.comp_apply, ite_mul, one_mul, zero_mul]

abbrev Marked := Ambient × Bool

def kernel (z : Frequency × Arch) : BoundedContinuousFunction (Marked × Marked) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a => entry z a.1 a.2,continuous_entry z.1 continuous_const continuous_fst continuous_snd⟩

theorem kernel_pair_measurable (P : ProbabilityMeasure Marked) :
    Measurable (pair kernel P) := by
  apply measurable_from_prod_countable_right
  intro i
  let f (t : Arch) (a : Marked × Marked) := kernel (i,t) a
  have hj : Continuous (fun a : Arch × (Marked × Marked) => kernel (i,a.1) a.2) :=
    continuous_entry i continuous_fst continuous_snd.fst continuous_snd.snd
  let _ : BorelSpace (Marked × Marked) := by infer_instance
  let _ : SecondCountableTopology (Marked × Marked) := by infer_instance
  let _ : BorelSpace (Arch × Marked × Marked) := Prod.borelSpace
  have hf : StronglyMeasurable (Function.uncurry f) := hj.stronglyMeasurable
  exact (hf.integral_prod_right (ν := (P.prod P : Measure (Marked × Marked)))).measurable

lemma tuple_scaled {j r : ℕ} (x : InBox j r) :
    realTuple (toCube (meshPoint x)) = (radius j r : ℝ)⁻¹ • integralTuple (raw x) := by
  funext i
  simp only [realTuple,integralTuple,Pi.smul_apply,← map_smul,meshPoint_cube]
  congr 1
  ext k
  simp [meshPoint,raw,Arc.shift_apply,div_eq_inv_mul]

namespace Cylinders
variable (A : Cylinders)

lemma compatible (j r : ℕ) : (A.grid j r).Compatible kernel (A.lists.point j r) := by
  intro z i k b c
  let x := A.site j r i
  let y := A.site j r k
  have hf : phase (Arc.α z.1)
      (Chart.form (finiteTuple z.1 (A.lists.point j r i)) (finiteTuple z.1 (A.lists.point j r k))) =
      phase (Arc.α z.1) (Chart.form (integralTuple (raw x)) (integralTuple (raw y))) :=
    phase_congruent z.1 (record_lift _ _) (record_lift _ _)
  change entry z _ _ = _
  rw [entry,hf]
  have hr (l) : realTuple (A.lists.point j r l).1 =
      (radius j r : ℝ)⁻¹ • (A.grid j r).lattice l := tuple_scaled (A.site j r l)
  dsimp only
  rw [hr i,hr k,form_smul_left,form_smul_right, smul_smul, ← sq,inv_pow]
  simp only [phase,Arc.Grid.mixed,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

/-- Only the limiting local and real bounds for general marked measures
are required here. All list, arc and weak-convergence data are explicit. -/
def arcs {μ : ProbabilityMeasure Ambient} (hm : A.Matches μ)
    {M : ℝ} (hmajor : ∀ j (P : ProbabilityMeasure Marked), P.map Prod.fst = A.level j →
      ∀ᵐ z ∂spectral, ‖pair kernel P z‖ ≤ frequencies.majorant M 5 z) :
    ArcData 4 A.lists (fun x y => Finite44.Quaternionic.form x y ≠ 0) spectral μ kernel
      (fun j => frequencies.minorArcBound
        (Real.sqrt (minorConstant 5 ((16 * (System.modulus j:ℝ))^20))) 5)
      (frequencies.majorant M 5) :=
  Arc.arcData A.lists A.grid (fun _ _ _ => rfl) radius_tendsto _ A.size_bound A.compatible
    A.level A.grid_tendsto (A.congruence_limit hm)
    (fun j P e => ⟨(kernel_pair_measurable P).aestronglyMeasurable,hmajor j P e⟩)

end Cylinders
end FiniteBorsuk.Hurwitz.Lattice
