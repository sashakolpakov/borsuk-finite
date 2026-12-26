module

public import FiniteBorsuk.RealSlices
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite character inversion on the real arithmetic chart

Both the residues and the characters are indexed by the product of the
prime-power rings. This proves the exact normalization of the congruence
integral, including at two. Finite levels embed in a common discrete
frequency space, giving increasing cutoffs. Real-variable inversion
for each character remains a separate input.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

open MeasureTheory Filter
open scoped Classical
attribute [local instance] primeFact

namespace System

abbrev Frequency (j : ℕ) := ∀ p : primesThrough j, ZMod (p.val.val ^ j)

/-- One character on the product of the prime-power residue rings. -/
def phase {j : ℕ} (a t : Frequency j) : ℂ := ∏ p, ZMod.stdAddChar (a p * t p)

theorem phase_norm {j : ℕ} (a t : Frequency j) : ‖phase a t‖ = 1 := by
  simp [phase, norm_prod, ZMod.stdAddChar_apply]

theorem phase_sum {j : ℕ} (t : Frequency j) :
    ∑ a : Frequency j, phase a t =
      if ∀ p, t p = 0 then ∏ p ∈ primesThrough j, ((p.val ^ j : ℕ) : ℂ) else 0 := by
  have h (p : primesThrough j) :
      (∑ x, ZMod.stdAddChar (x * t p)) =
      if t p = 0 then ((p.val.val ^ j : ℕ) : ℂ) else 0 := by
    rw [AddChar.sum_mulShift (t p) (ZMod.isPrimitive_stdAddChar _), ZMod.card]
    split <;> simp
  rw [Finset.prod_subtype (primesThrough j) (p := fun p => p ∈ primesThrough j) (fun _ => Iff.rfl)]
  unfold phase
  rw [← Fintype.prod_sum (fun p : primesThrough j => fun x => ZMod.stdAddChar (x * t p))]
  simp only [h, Finset.prod_ite_zero, Finset.mem_univ, forall_const]
  infer_instance

variable {n : ℕ} (A : System n)

def chartResidue (j : ℕ) (b b' : A.Params) : Frequency j := fun p =>
  PadicInt.toZModPow j ((A p.val).plane.chart (b p.val) ⬝ᵥ (A p.val).plane.chart (b' p.val))

def character {j : ℕ} (a : Frequency j) (b b' : A.Params) : ℂ :=
  phase a (A.chartResidue j b b')

theorem character_identity (j : ℕ) (b b' : A.Params) :
    (∑ a : Frequency j, (A.character a b b').re) =
      if A.paired j b b' then ∏ p ∈ primesThrough j, ((p.val ^ j : ℕ) : ℝ) else 0 := by
  unfold character
  rw [← Complex.re_sum, phase_sum]
  have h : (∀ p, A.chartResidue j b b' p = 0) ↔ A.paired j b b' := Iff.rfl
  simp only [h]
  split
  · rw [← Nat.cast_prod, ← Nat.cast_prod, Complex.natCast_re]
  · rfl

/-- A chart-dot residue fiber is closed since it is the preimage of a
closed p-adic ball under the continuous p-adic dot product. -/
theorem chartResidue_closed {j : ℕ} (p : primesThrough j) (r : ZMod (p.val.val^j)) :
    IsClosed {z : A.Params × A.Params | A.chartResidue j z.1 z.2 p = r} := by
  obtain ⟨s, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow j) r
  have h : Continuous (fun b : A.Params => (b p.val).val) :=
    continuous_subtype_val.comp (continuous_apply p.val)
  have hd := (h.comp (continuous_fst (Y := A.Params))).sub (h.comp continuous_snd)
  have hker (v : ℤ_[p.val.val]) :
      PadicInt.toZModPow j v = PadicInt.toZModPow j s ↔
      ‖v - s‖ ≤ (p.val.val : ℝ) ^ (-(j : ℤ)) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      PadicInt.norm_le_pow_iff_mem_span_pow]
  unfold chartResidue
  simp_rw [Plane.chart_dot, hker]
  exact isClosed_le ((continuous_const.mul (hd.dotProduct hd)).sub continuous_const).norm
    continuous_const

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

theorem character_measurable {j : ℕ} (a : Frequency j) :
    Measurable (fun z : A.Params × A.Params => A.character a z.1 z.2) := by
  unfold character phase
  apply Finset.measurable_fun_prod
  intro p _
  let v (z : A.Params × A.Params) := A.chartResidue j z.1 z.2 p
  have he (z : A.Params × A.Params) :
      ZMod.stdAddChar (a p * v z) =
        ∑ r, if v z = r then ZMod.stdAddChar (a p * r) else 0 :=
    (Fintype.sum_ite_eq (v z) (fun r => ZMod.stdAddChar (a p * r))).symm
  change Measurable (fun z => ZMod.stdAddChar (a p * v z))
  simp_rw [he]
  apply Finset.measurable_fun_sum
  intro r _
  exact Measurable.ite (A.chartResidue_closed p r).measurableSet measurable_const measurable_const

def characterIntegral (G : A.Params → A.Params → ℝ) {j : ℕ} (a : Frequency j) : ℝ :=
  ∫ z : A.Params × A.Params, (A.character a z.1 z.2).re * G z.1 z.2 ∂A.law.prod A.law

theorem character_integrable (G : A.Params → A.Params → ℝ)
    (hG : Integrable (Function.uncurry G) (A.law.prod A.law)) {j : ℕ} (a : Frequency j) :
    Integrable (fun z : A.Params × A.Params => (A.character a z.1 z.2).re * G z.1 z.2)
      (A.law.prod A.law) := by
  refine hG.bdd_mul (c := 1)
    (Complex.measurable_re.comp (A.character_measurable a)).aestronglyMeasurable
    (Eventually.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (phase_norm _ _)

/-- Fourier inversion on the product of prime-power rings, with the
normalizing factor from the manuscript and both endpoints in the chart. -/
theorem character_sum (G : A.Params → A.Params → ℝ)
    (hG : Integrable (Function.uncurry G) (A.law.prod A.law)) (j : ℕ) :
    (∑ a : Frequency j, A.characterIntegral G a) = A.pairIntegral G j := by
  have hi (a : Frequency j) (_ : a ∈ Finset.univ) := A.character_integrable G hG a
  unfold characterIntegral pairIntegral
  rw [← integral_finsetSum _ hi, integral_prod _ (integrable_finsetSum _ hi)]
  simp_rw [← Finset.sum_mul, character_identity, ite_mul, zero_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b'
  split <;> simp

namespace Mark

variable {A} {Ω : Type*} [MeasurableSpace Ω] (f g : Mark A Ω)
  (κ : Measure Ω) [IsProbabilityMeasure κ]

theorem pairs_integrable :
    Integrable (Function.uncurry (f.pairs g κ)) (A.law.prod A.law) :=
  Integrable.of_bound (f.pairs_measurable g (κ := κ)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => f.pairs_norm_le g _ _)

theorem character_sum (j : ℕ) :
    (∑ a : Frequency j, A.characterIntegral (f.pairs g κ) a) = A.pairIntegral (f.pairs g κ) j :=
  A.character_sum _ (f.pairs_integrable g κ) j

end Mark
end System
end FiniteBorsuk.RealTransfer

namespace FiniteBorsuk.RealTransfer.System
open MeasureTheory Filter
open scoped Classical
attribute [local instance] FiniteBorsuk.RealTransfer.primeFact

abbrev ScalarRing := ∀ p : Nat.Primes, ℤ_[p.val]

/-- The character on the full product represented by a finite frequency. -/
def evaluateFrequency {j : ℕ} (a : Frequency j) (x : ScalarRing) : ℂ :=
  phase a (fun p => PadicInt.toZModPow j (x p.val))

theorem evaluateFrequency_injective (j : ℕ) :
    Function.Injective (evaluateFrequency (j := j)) := by
  intro a b h
  funext q
  let x : ScalarRing := fun p => if p = q.val then 1 else 0
  have he (u : Frequency j) : evaluateFrequency u x = ZMod.stdAddChar (u q) := by
    unfold evaluateFrequency phase
    rw [Finset.prod_eq_single q]
    · simp [x]
    · intro r _ hne
      have hne' : r.val ≠ q.val := fun hr => hne (Subtype.ext hr)
      simp [x, hne', AddChar.map_zero_eq_one]
    · simp
  apply ZMod.injective_stdAddChar
  rw [← he, ← he, h]

private theorem raise_local {p : ℕ} [hp : Fact p.Prime] {j k : ℕ} (h : j ≤ k)
    (a : ZMod (p^j)) (x : ℤ_[p]) :
    ZMod.stdAddChar ((↑(a.val * p^(k-j)) : ZMod (p^k)) * PadicInt.toZModPow k x) =
      ZMod.stdAddChar (a * PadicInt.toZModPow j x) := by
  let b := (PadicInt.toZModPow k x).val
  have hb : (b : ZMod (p^k)) = PadicInt.toZModPow k x := ZMod.natCast_zmod_val _
  have hb' : (b : ZMod (p^j)) = PadicInt.toZModPow j x := by
    let f := ZMod.castHom (pow_dvd_pow p h) (ZMod (p^j))
    rw [← map_natCast f, hb]
    exact PadicInt.cast_toZModPow j k h x
  have hc {N : ℕ} [NeZero N] (r : ℕ) :
      ZMod.stdAddChar (r : ZMod N) = Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (N : ℂ)) := by
    simpa only [Int.cast_natCast] using ZMod.stdAddChar_coe (N := N) (r : ℤ)
  have ha : (a.val : ZMod (p^j)) = a := ZMod.natCast_zmod_val _
  rw [← hb, ← hb', ← Nat.cast_mul, hc]
  conv_rhs => rw [← ha, ← Nat.cast_mul, hc]
  congr 1
  push_cast
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [show (p : ℂ)^k = (p : ℂ)^j * (p : ℂ)^(k-j) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp

theorem primesThrough_mono : Monotone primesThrough := by
  intro j k h p hp
  rw [primesThrough, Set.Finite.mem_toFinset] at hp ⊢
  exact (show p.val ≤ j from hp).trans h

def raiseFrequency {j k : ℕ} (_h : j ≤ k) (a : Frequency j) : Frequency k := fun p =>
  if hp : p.val ∈ primesThrough j then
    ((↑((a ⟨p.val, hp⟩).val * p.val.val^(k-j))) : ZMod (p.val.val^k)) else 0

theorem evaluate_raise {j k : ℕ} (h : j ≤ k) (a : Frequency j) :
    evaluateFrequency (raiseFrequency h a) = evaluateFrequency a := by
  funext x
  let g (p : Nat.Primes) := if hp : p ∈ primesThrough j then
    ZMod.stdAddChar (a ⟨p,hp⟩ * PadicInt.toZModPow j (x p)) else 1
  calc
    _ = ∏ p ∈ primesThrough k, g p := by
      rw [Finset.prod_subtype (primesThrough k) (p := fun p => p ∈ primesThrough k) (fun _ => Iff.rfl)]
      unfold evaluateFrequency phase
      refine Finset.prod_congr rfl ?_
      intro p _
      by_cases hp : p.val ∈ primesThrough j
      · simp only [raiseFrequency, hp, dite_true, g]
        exact raise_local h _ _
      · simp [raiseFrequency, hp, g, AddChar.map_zero_eq_one]
    _ = ∏ p ∈ primesThrough j, g p :=
      (Finset.prod_subset (primesThrough_mono h) (fun _ _ hp => by simp [g, hp])).symm
    _ = _ := by
      rw [Finset.prod_subtype (primesThrough j) (p := fun p => p ∈ primesThrough j) (fun _ => Iff.rfl)]
      unfold evaluateFrequency phase
      exact Finset.prod_congr rfl fun p _ => by simp [g, p.prop]

/-- Each global arithmetic frequency is a character at some finite level.
Equality is equality as functions on the entire profinite scalar ring. -/
def GlobalFrequency := {χ : ScalarRing → ℂ // ∃ j, ∃ a : Frequency j, evaluateFrequency a = χ}

def embedFrequency (j : ℕ) : Frequency j ↪ GlobalFrequency where
  toFun a := ⟨evaluateFrequency a, j, a, rfl⟩
  inj' := by
    intro a b h
    exact evaluateFrequency_injective j (congrArg Subtype.val h)

def cutoff (j : ℕ) := Set.range (embedFrequency j)

theorem cutoff_mono : Monotone cutoff := by
  intro j k h χ hχ
  obtain ⟨a, rfl⟩ := hχ
  exact ⟨raiseFrequency h a, Subtype.ext (evaluate_raise h a)⟩

theorem eventually_cutoff (χ : GlobalFrequency) : ∀ᶠ j in atTop, χ ∈ cutoff j := by
  obtain ⟨j, a, ha⟩ := χ.prop
  filter_upwards [eventually_ge_atTop j] with k hk
  exact cutoff_mono hk (show χ ∈ cutoff j from ⟨a, Subtype.ext ha⟩)

instance : Countable GlobalFrequency := by
  apply Function.Surjective.countable (f := fun v : Σ j, Frequency j => embedFrequency v.1 v.2)
  intro χ
  obtain ⟨j, a, ha⟩ := χ.prop
  exact ⟨⟨j, a⟩, Subtype.ext ha⟩

instance : MeasurableSpace GlobalFrequency := ⊤
instance : MeasurableSingletonClass GlobalFrequency := ⟨fun _ => trivial⟩

theorem cutoff_finite (j : ℕ) : (cutoff j).Finite := Set.finite_range _
theorem cutoff_measurable (j : ℕ) : MeasurableSet (cutoff j) := (cutoff_finite j).measurableSet

/-- A finite cutoff of the full frequency integral is exactly the sum
over the prime-power tuples, without repeated representations of the same
character. The second factor can be the real line with Lebesgue measure. -/
theorem spectral_sum {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (k : GlobalFrequency × X → ℝ) (hk : Integrable k (Measure.count.prod μ)) (j : ℕ) :
    (∑ a : Frequency j, ∫ x, k (embedFrequency j a, x) ∂μ) =
      ∫ z, (Prod.fst ⁻¹' cutoff j).indicator k z ∂Measure.count.prod μ := by
  let S := Finset.univ.map (embedFrequency j)
  have he : cutoff j = (S : Set GlobalFrequency) := by
    ext χ
    simp [S, cutoff]
  let F (χ : GlobalFrequency) := ∫ x, k (χ, x) ∂μ
  have hi : Integrable F Measure.count := hk.integral_prod_left
  rw [integral_prod _ (hk.indicator (measurable_fst (cutoff_measurable j)))]
  have ht (χ : GlobalFrequency) :
      (∫ x, (Prod.fst ⁻¹' cutoff j).indicator k (χ,x) ∂μ) = (cutoff j).indicator F χ := by
    by_cases h : χ ∈ cutoff j <;> simp [h, F]
  simp_rw [ht]
  rw [integral_indicator (cutoff_measurable j), he, setIntegral_finset S hi.integrableOn]
  simp [S, Finset.sum_map, measureReal_def, F]

end FiniteBorsuk.RealTransfer.System
