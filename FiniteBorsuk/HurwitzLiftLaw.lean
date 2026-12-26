module

public import FiniteBorsuk.HurwitzMatching

/-!
# The law of the arithmetic coordinates at a fixed cutoff

Start from any continuous arithmetic parametrization uniform on the
permitted residues at level j. Add an independent Haar vector times
the level-j modulus. At every finer precision the new digits are then
uniform over all compatible extensions, even when several parameters
have the same original residue.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (ScalarRing residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete
  ambientMetric ambientMeas digitsMetric

abbrev arithmeticBorel : MeasurableSpace Arithmetic := borel _
attribute [local instance] arithmeticBorel
instance : BorelSpace Arithmetic := ⟨rfl⟩

def uniformArithmetic : Measure Arithmetic :=
  Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure uniformArithmetic where
  measure_univ := by unfold uniformArithmetic; exact Measure.addHaarMeasure_self

instance : uniformArithmetic.IsAddLeftInvariant := by
  unfold uniformArithmetic
  infer_instance

/-- Forgetting a multiple of the modulus does not change any digit. -/
theorem digits_add_modulus (j : ℕ) (v u : Arithmetic) :
    digits j (v + (System.modulus j : Arithmetic) * u) = digits j v := by
  funext i p
  have hd : p.val.val^j ∣ System.modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [digits, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, map_add, map_mul,
    map_natCast, hz, zero_mul, add_zero]

private theorem local_divisible {j : ℕ} {v u : Arithmetic} (h : digits j v = digits j u)
    (i : Axis) (p : Nat.Primes) : (System.modulus j : ℤ_[p.val]) ∣ v i p - u i p := by
  rw [System.modulus, Nat.cast_prod]
  apply Fintype.prod_dvd_of_coprime
  · intro a b hab
    exact (Nat.coprime_pow_primes j j a.val.prop b.val.prop
      (fun he => hab (Subtype.ext (Subtype.ext he)))).cast
  intro a
  rw [Nat.cast_pow]
  by_cases he : p = a.val
  · subst p
    have hz : PadicInt.toZModPow j (v i a.val) = PadicInt.toZModPow j (u i a.val) :=
      congrFun (congrFun h i) a
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at hz
    exact hz
  · have hu : IsUnit (a.val.val : ℤ_[p.val]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        ((Nat.coprime_primes p.prop a.val.prop).mpr fun h => he (Subtype.ext h)))
    exact (hu.pow j).dvd

/-- Equality of reduced vectors characterizes exactly the translates
obtainable with integral noise. -/
theorem digits_eq_iff_add_modulus (j : ℕ) (v u : Arithmetic) :
    digits j v = digits j u ↔ ∃ w : Arithmetic, u + (System.modulus j : Arithmetic) * w = v := by
  constructor
  · intro h
    choose w hw using local_divisible h
    refine ⟨w, ?_⟩
    funext i p
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [← hw, add_sub_cancel]
  · rintro ⟨w, rfl⟩
    exact digits_add_modulus j u w

private lemma digits_add (s : ℕ) (v w : Arithmetic) :
    digits s (v+w) = digits s v + digits s w := by
  funext i p
  exact map_add (PadicInt.toZModPow s) (v i p.val) (w i p.val)

private def noiseZero (j s : ℕ) : ℝ :=
  ∫ w, if digits s ((System.modulus j : Arithmetic) * w) = 0 then (1 : ℝ) else 0 ∂uniformArithmetic

private theorem noise_integral {j s : ℕ} (h : j ≤ s) (u v : Arithmetic) :
    (∫ w, if digits s (u + (System.modulus j : Arithmetic) * w) = digits s v
      then (1 : ℝ) else 0 ∂uniformArithmetic) =
      if digits j u = digits j v then noiseZero j s else 0 := by
  by_cases he : digits j u = digits j v
  · rw [ite_eq_left he]
    obtain ⟨x,hx⟩ := (digits_eq_iff_add_modulus _ _ _).mp he.symm
    rw [← integral_add_left_eq_self (fun w => if digits s (u + (System.modulus j : Arithmetic) * w) =
        digits s v then (1 : ℝ) else 0) x]
    apply integral_congr_ae
    filter_upwards with w
    rw [mul_add, ← add_assoc, hx, digits_add]
    simp only [add_eq_left]
  · rw [ite_eq_right he]
    have hz (w : Arithmetic) : digits s (u + (System.modulus j : Arithmetic) * w) ≠ digits s v :=
      fun hw => he ((digits_add_modulus j u w).symm.trans (digits_nested h hw))
    simp [hz]

lemma continuous_arithmetic_digits (s : ℕ) : Continuous (digits s) := by
  let c : Cube := toCube 0
  exact ((continuous_observe s).comp
    (continuous_const (y := c) |>.prodMk (continuous_id (X := Arithmetic)))).snd

variable {G : Type*} (a : G → Arithmetic)

def liftArithmetic (j : ℕ) (z : G × Arithmetic) : Arithmetic :=
  a z.1 + (System.modulus j : Arithmetic) * z.2

lemma liftArithmetic_digits (j : ℕ) (z : G × Arithmetic) :
    digits j (liftArithmetic a j z) = digits j (a z.1) :=
  digits_add_modulus _ _ _

variable [TopologicalSpace G]

lemma continuous_liftArithmetic (ha : Continuous a) (j : ℕ) :
    Continuous (liftArithmetic a j) :=
  (ha.comp continuous_fst).add (continuous_const.mul continuous_snd)

namespace Cylinders

variable (A : Cylinders)

lemma allowed_record {j s : ℕ} (h : j ≤ s) (v : Axis → ℤ) :
    record s v ∈ A.allowed j s ↔ record j v ∈ A.residues j := by
  rw [allowed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨u,hu,hm⟩
    have he : record j v = record j u := digits_nested h hu.symm
    exact he.symm ▸ hm
  · exact fun hm => ⟨v,rfl,hm⟩

variable [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsProbabilityMeasure ρ]
  (ha : Continuous a) {j s : ℕ} (h : j ≤ s)
  (hρ : ∀ f : Digits j → ℝ, (∫ z, f (digits j (a z)) ∂ρ) =
    (∑ t ∈ A.residues j, f t) / (A.residues j).card)

private def testFiber (a : G → Arithmetic) (j s : ℕ) (t : Digits s)
    (z : G × Arithmetic) : ℝ :=
  if digits s (liftArithmetic a j z) = t then 1 else 0

include ha in
private lemma testFiber_integrable (j s : ℕ) (t : Digits s) :
    Integrable (testFiber a j s t) (ρ.prod uniformArithmetic) := by
  have hm := (isClosed_eq ((continuous_arithmetic_digits s).comp (continuous_liftArithmetic a ha j))
    (continuous_const (y := t))).measurableSet
  apply ((integrable_const (μ := ρ.prod uniformArithmetic) (1 : ℝ)).indicator hm).congr
  filter_upwards with z
  simp [Set.indicator_apply, testFiber]

include ha h hρ in
private lemma testFiber_integral (t : Digits s) :
    (∫ z, testFiber a j s t z ∂ρ.prod uniformArithmetic) =
      if t ∈ A.allowed j s then noiseZero j s / (A.residues j).card else 0 := by
  obtain ⟨v,rfl⟩ := record_surjective s t
  rw [integral_prod _ (testFiber_integrable a ρ ha j s _)]
  simp only [A.allowed_record h]
  let g (u : Digits j) := if u = record j v then noiseZero j s else 0
  calc
    _ = ∫ z, g (digits j (a z)) ∂ρ :=
      integral_congr_ae (Eventually.of_forall fun z => noise_integral h (a z)
        (fun i => (v i : ScalarRing)))
    _ = _ := by
      rw [hρ g]
      by_cases hv : record j v ∈ A.residues j <;> simp [g,hv]

include ha h hρ in
private lemma weighted_lift (f : Digits s → ℝ) :
    (∫ z, f (digits s (liftArithmetic a j z)) ∂ρ.prod uniformArithmetic) =
      (∑ t ∈ A.allowed j s, f t) * (noiseZero j s / (A.residues j).card) := by
  let F (t : Digits s) (z : G × Arithmetic) := f t * testFiber a j s t z
  have hi (t : Digits s) (_ : t ∈ Finset.univ) : Integrable (F t) (ρ.prod uniformArithmetic) :=
    (testFiber_integrable a ρ ha j s t).const_mul _
  have he (z : G × Arithmetic) : f (digits s (liftArithmetic a j z)) = ∑ t, F t z := by
    simp [F, testFiber]
  rw [show (fun z => f (digits s (liftArithmetic a j z))) = (fun z => ∑ t, F t z)
    from funext he, integral_finsetSum _ hi, Finset.sum_mul]
  simp_rw [F, integral_const_mul, testFiber_integral a A ρ ha h hρ, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simp

include ha h hρ in
/-- Uniformity of all finer digits for a chart thickened at level j. -/
theorem uniform_lift (f : Digits s → ℝ) :
    (∫ z, f (digits s (liftArithmetic a j z)) ∂ρ.prod uniformArithmetic) =
      (∑ t ∈ A.allowed j s, f t) / (A.allowed j s).card := by
  have hc : (0 : ℝ) < (A.allowed j s).card := Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have hu := weighted_lift a A ρ ha h hρ (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hu
  rw [weighted_lift a A ρ ha h hρ, eq_div_iff hc.ne', mul_assoc,
    mul_comm _ ((A.allowed j s).card : ℝ), ← hu, mul_one]

end Cylinders

/-- The polar shell and a thickened arithmetic point, combined in the grid space. -/
def liftedPoint (j : ℕ) (z : (G × Arithmetic) × (S × ℝ)) : Ambient :=
  (toCube (fromPolar z.2), liftArithmetic a j z.1)

theorem continuous_liftedPoint (ha : Continuous a) (j : ℕ) :
    Continuous (liftedPoint a j) :=
  (continuous_toCube.comp (continuous_fromPolar.comp continuous_snd)).prodMk
    ((continuous_liftArithmetic a ha j).comp continuous_fst)

variable [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsProbabilityMeasure ρ]
  (A : Cylinders) (ha : Continuous a) {j : ℕ}
  (hρ : ∀ f : Digits j → ℝ, (∫ z, f (digits j (a z)) ∂ρ) =
    (∑ t ∈ A.residues j, f t) / (A.residues j).card)

include ha hρ in
/-- The actual level-j law is the product parametrization with independent noise.
This also supplies the integration map for estimates on the finite cutoff. -/
theorem Cylinders.lift_preserving :
    MeasurePreserving (liftedPoint a j)
      ((ρ.prod uniformArithmetic).prod (polarLaw : Measure (S × ℝ)))
      (A.level j : Measure Ambient) := by
  let μ := (ρ.prod uniformArithmetic).prod (polarLaw : Measure (S × ℝ))
  have hm : Measurable (liftedPoint a j) := (continuous_liftedPoint a ha j).measurable
  let ν : ProbabilityMeasure Ambient := ⟨μ.map (liftedPoint a j),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance⟩
  have hp : MeasurePreserving (liftedPoint a j) μ (ν : Measure Ambient) := ⟨hm,rfl⟩
  have he : A.level j = ν := by
    refine A.level_of_product (ρ.prod uniformArithmetic) (polarLaw : Measure (S × ℝ))
      (liftArithmetic a j) fromPolar hp polar_shell j ?_
    exact fun _ h => A.uniform_lift a ρ ha h hρ
  rw [he]
  exact hp

end FiniteBorsuk.Hurwitz.Lattice

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice
attribute [local instance] primeFact residueTopology residueDiscrete
  ambientMetric ambientMeas arithmeticBorel digitsMetric

variable (A : System) [MeasurableSpace A.Base] [BorelSpace A.Base]

/-- Distribution of the lifted chart at every finer level. -/
theorem lift_average {j s : ℕ} (h : j ≤ s) (f : Digits s → ℝ) :
    (∫ z, f (digits s (liftArithmetic A.arithmetic j z)) ∂A.law.prod uniformArithmetic) =
      (∑ t ∈ A.cylinders.allowed j s, f t) / (A.cylinders.allowed j s).card :=
  A.cylinders.uniform_lift A.arithmetic A.law A.continuous_arithmetic h (A.digits_uniform j) f

/-- Parametrization at finite precision, corresponding to `place_preserving`
for the limiting marginal. -/
theorem liftedPoint_preserving (j : ℕ) :
    MeasurePreserving (liftedPoint A.arithmetic j)
      ((A.law.prod uniformArithmetic).prod (polarLaw : Measure (S × ℝ)))
      (A.cylinders.level j : Measure Ambient) :=
  A.cylinders.lift_preserving A.arithmetic A.law A.continuous_arithmetic (A.digits_uniform j)

end FiniteBorsuk.Hurwitz.Chart.Local.System
