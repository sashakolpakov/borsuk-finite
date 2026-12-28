import FiniteBorsuk.RealLaws

/-!
# Uniform finite residues of the lifted real chart

A fiber at observation precision s has two factors. The parameter
must give the prescribed chart at precision min(j,s). Given this,
the higher digits are a translate of the zero fiber of the noise.
Equality of reduced chart points is equality of the doubled parameters,
so the first factor is also a translate, including at the prime two.
-/

noncomputable section
namespace FiniteBorsuk.RealTransfer.System
open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact integralBorel residueTopology residueDiscrete digitsMetric

local instance uniform_invariant : uniformIntegral.IsAddLeftInvariant := by
  unfold uniformIntegral
  infer_instance

/-- Forgetting a multiple of the modulus does not change any digit. -/
theorem digits_add_modulus (j : ℕ) (v u : IntegralSpace) :
    digits j (v + (modulus j : IntegralSpace) * u) = digits j v := by
  funext i p
  have hd : p.val.val^j ∣ modulus j := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  simp only [digits, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, map_add, map_mul,
    map_natCast, hz, zero_mul, add_zero]

private theorem local_divisible {j : ℕ} {v u : IntegralSpace} (h : digits j v = digits j u)
    (i : Fin 9) (p : Nat.Primes) : (modulus j : ℤ_[p.val]) ∣ v i p - u i p := by
  rw [modulus, Nat.cast_prod]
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
theorem digits_eq_iff_add_modulus (j : ℕ) (v u : IntegralSpace) :
    digits j v = digits j u ↔ ∃ w : IntegralSpace, u + (modulus j : IntegralSpace) * w = v := by
  constructor
  · intro h
    choose w hw using local_divisible h
    refine ⟨w, ?_⟩
    funext i p
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply]
    rw [← hw, add_sub_cancel]
  · rintro ⟨w, rfl⟩
    exact digits_add_modulus j u w

private theorem digits_min (j s : ℕ) (v w : IntegralSpace) :
    digits (min j s) (v + (modulus j : IntegralSpace) * w) = digits (min j s) v :=
  digits_nested _ j (min_le_left _ _) _ _ (digits_add_modulus j v w)

private theorem noise_iff (j s : ℕ) (u v : IntegralSpace) :
    (∃ w : IntegralSpace, digits s (u + (modulus j : IntegralSpace) * w) = digits s v) ↔
      digits (min j s) u = digits (min j s) v := by
  constructor
  · rintro ⟨w, hw⟩
    exact (digits_min j s u w).symm.trans (digits_nested _ s (min_le_right _ _) _ _ hw)
  · intro h
    rcases le_total j s with he | he
    · rw [min_eq_left he] at h
      obtain ⟨w, hw⟩ := (digits_eq_iff_add_modulus _ _ _).mp h.symm
      exact ⟨w, congrArg (digits s) hw⟩
    · refine ⟨0, ?_⟩
      rw [min_eq_right he] at h
      simpa using h

variable (A : System 9)

def liftDigits (j s : ℕ) (x : A.Params × IntegralSpace) : Digits s :=
  digits s (A.chartVector x.1 + (modulus j : IntegralSpace) * x.2)

def allowed (j s : ℕ) : Finset (Digits s) :=
  Finset.univ.filter (fun t => ∃ x, A.liftDigits j s x = t)

theorem mem_allowed (j s : ℕ) (x : A.Params × IntegralSpace) :
    A.liftDigits j s x ∈ A.allowed j s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩

theorem allowed_nonempty (j s : ℕ) : (A.allowed j s).Nonempty :=
  ⟨_, A.mem_allowed j s (0,0)⟩

theorem lift_digits_iff (j s : ℕ) (h : j ≤ s) (u : IntegralSpace) :
    digits s u ∈ A.allowed j s ↔ ∃ b : A.Params, digits j u = digits j (A.chartVector b) := by
  rw [allowed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨⟨b,w⟩, he⟩
    exact ⟨b, (digits_nested j s h _ _ he.symm).trans (digits_add_modulus j _ _)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨w, hw⟩ := (digits_eq_iff_add_modulus _ _ _).mp hb
    exact ⟨(b,w), congrArg (digits s) hw⟩

/-- The original integer-grid predicate can be tested at any finer level. -/
theorem digits_admissible (j s : ℕ) (h : j ≤ s) (x : Fin 9 → ℤ) :
    digits s (fun i => (x i : ScalarRing)) ∈ A.allowed j s ↔ A.admissible j x := by
  rw [A.lift_digits_iff j s h]
  refine exists_congr fun b => ?_
  constructor
  · intro he p i
    simpa only [digits, Pi.intCast_apply, map_intCast, chartVector] using
      congrFun (congrFun he i) p
  · intro he
    funext i p
    simpa only [digits, Pi.intCast_apply, map_intCast, chartVector] using he p i

/-- The chart is injective in twice the parameter at each finite level. -/
theorem chart_digits_iff (s : ℕ) (b c : A.Params) :
    digits s (A.chartVector b) = digits s (A.chartVector c) ↔
      ∀ p : primesThrough s, (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s b p =
        (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s c p := by
  have h (p : primesThrough s) :
      (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s b p =
        (2 : ZMod (p.val.val^s)) • A.reduction (primesThrough s) s c p ↔
      ∀ i, digits s (A.chartVector b) i p = digits s (A.chartVector c) i p := by
    let f := PadicInt.toZModPow (p := p.val.val) s
    let P := (A p.val).plane
    change (2 : ZMod (p.val.val^s)) • P.mapL f (b p.val) =
      (2 : ZMod (p.val.val^s)) • P.mapL f (c p.val) ↔
        ∀ i, (f ∘ P.chart (b p.val)) i = (f ∘ P.chart (c p.val)) i
    rw [← (P.map f).chart_eq_iff, ← P.map_chart, ← P.map_chart]
    exact funext_iff
  constructor
  · exact fun he p => (h p).mpr fun i => congrFun (congrFun he i) p
  · exact fun he => funext fun i => funext fun p => (h p).mp (he p) i

theorem chart_digits_shift (s : ℕ) (b c : A.Params) :
    digits s (A.chartVector (c + b)) = digits s (A.chartVector c) ↔
    digits s (A.chartVector b) = digits s (A.chartVector 0) := by
  rw [A.chart_digits_iff, A.chart_digits_iff]
  exact forall_congr' fun p => by
    simp only [map_add, Pi.add_apply, smul_add, map_zero, Pi.zero_apply, smul_zero,
      add_eq_left]

theorem continuous_liftDigits (j s : ℕ) : Continuous (A.liftDigits j s) :=
  (continuous_digits s).comp ((A.continuous_chartVector.comp continuous_fst).add
    (continuous_const.mul continuous_snd))

private lemma digits_add (s : ℕ) (v w : IntegralSpace) :
    digits s (v+w) = digits s v + digits s w := by
  funext i p
  exact map_add (PadicInt.toZModPow s) (v i p.val) (w i p.val)

/-- Haar mass of the zero fiber for the noise alone. -/
private def noiseZero (j s : ℕ) : ℝ :=
  ∫ w, if digits s ((modulus j : IntegralSpace) * w) = 0 then (1 : ℝ) else 0 ∂uniformIntegral

private theorem noise_integral (j s : ℕ) (u v : IntegralSpace) :
    (∫ w, if digits s (u + (modulus j : IntegralSpace) * w) = digits s v
      then (1 : ℝ) else 0 ∂uniformIntegral) =
      if digits (min j s) u = digits (min j s) v then noiseZero j s else 0 := by
  by_cases he : digits (min j s) u = digits (min j s) v
  · rw [ite_eq_left he]
    obtain ⟨x,hx⟩ := (noise_iff j s u v).mpr he
    rw [← integral_add_left_eq_self (fun w => if digits s (u + (modulus j : IntegralSpace) * w) =
        digits s v then (1 : ℝ) else 0) x]
    apply integral_congr_ae
    filter_upwards with w
    rw [mul_add, ← add_assoc, digits_add, hx]
    simp only [add_eq_left]
  · rw [ite_eq_right he]
    have hz (w : IntegralSpace) : digits s (u + (modulus j : IntegralSpace) * w) ≠ digits s v :=
      fun hw => he ((noise_iff j s u v).mp ⟨w,hw⟩)
    simp [hz]

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

private theorem fiber_integrable (j s : ℕ) (t : Digits s) :
    Integrable (fun x => if A.liftDigits j s x = t then (1 : ℝ) else 0)
      (A.law.prod uniformIntegral) := by
  have h := (isClosed_eq (A.continuous_liftDigits j s)
    (continuous_const (y := t))).measurableSet
  apply ((integrable_const (μ := A.law.prod uniformIntegral) (1 : ℝ)).indicator h).congr
  filter_upwards with x
  simp [Set.indicator_apply]

private def fiberMass (j s : ℕ) (t : Digits s) : ℝ :=
  ∫ x, if A.liftDigits j s x = t then (1 : ℝ) else 0 ∂A.law.prod uniformIntegral

private theorem fiberMass_lift (j s : ℕ) (c : A.Params) (w : IntegralSpace) :
    A.fiberMass j s (A.liftDigits j s (c,w)) =
      ∫ b, if digits (min j s) (A.chartVector b) = digits (min j s) (A.chartVector 0)
        then noiseZero j s else 0 ∂A.law := by
  unfold fiberMass
  rw [integral_prod _ (A.fiber_integrable _ _ _)]
  let F (b : A.Params) := ∫ u, if A.liftDigits j s (b,u) = A.liftDigits j s (c,w)
    then (1 : ℝ) else 0 ∂uniformIntegral
  rw [← integral_add_left_eq_self F c]
  apply integral_congr_ae
  filter_upwards with b
  refine (noise_integral j s (A.chartVector (c+b))
    (A.chartVector c + (modulus j : IntegralSpace) * w)).trans ?_
  rw [digits_min]
  simp only [A.chart_digits_shift]

private theorem fiberMass_eq (j s : ℕ) (t : Digits s) (ht : t ∈ A.allowed j s) :
    A.fiberMass j s t = A.fiberMass j s (A.liftDigits j s (0,0)) := by
  obtain ⟨⟨c,w⟩,rfl⟩ := (Finset.mem_filter.mp ht).2
  rw [A.fiberMass_lift, A.fiberMass_lift]

private theorem lift_integral (j s : ℕ) (g : Digits s → ℝ) :
    (∫ x, g (A.liftDigits j s x) ∂A.law.prod uniformIntegral) =
      (∑ t ∈ A.allowed j s, g t) * A.fiberMass j s (A.liftDigits j s (0,0)) := by
  let H (t : Digits s) (x : A.Params × IntegralSpace) :=
    g t * (if A.liftDigits j s x = t then (1 : ℝ) else 0)
  have hi (t : Digits s) (_ : t ∈ A.allowed j s) :
      Integrable (H t) (A.law.prod uniformIntegral) :=
    (A.fiber_integrable j s t).const_mul _
  have hg (x : A.Params × IntegralSpace) :
      g (A.liftDigits j s x) = ∑ t ∈ A.allowed j s, H t x := by
    simp [H, A.mem_allowed j s x]
  calc
    _ = ∫ x, ∑ t ∈ A.allowed j s, H t x ∂A.law.prod uniformIntegral :=
      integral_congr_ae (Eventually.of_forall hg)
    _ = _ := by
      rw [integral_finsetSum _ hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      unfold H
      rw [integral_const_mul, ← A.fiberMass_eq j s t ht]
      rfl

/-- The normalized lifted law is exactly uniform over the allowed
residue vectors at every observation level, in either order of j and s. -/
theorem lift_average (j s : ℕ) (g : Digits s → ℝ) :
    (∫ x, g (A.liftDigits j s x) ∂A.law.prod uniformIntegral) =
      (∑ t ∈ A.allowed j s, g t) / (A.allowed j s).card := by
  have hc : (0 : ℝ) < (A.allowed j s).card :=
    Nat.cast_pos.mpr (A.allowed_nonempty j s).card_pos
  have hu := A.lift_integral j s (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hu
  rw [A.lift_integral, eq_div_iff hc.ne', mul_assoc, mul_comm _ ((A.allowed j s).card : ℝ),
    ← hu, mul_one]

end FiniteBorsuk.RealTransfer.System
