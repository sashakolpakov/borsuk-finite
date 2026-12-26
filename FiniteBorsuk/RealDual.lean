import FiniteBorsuk.RealFiber

/-!
# The radical of a character on the rank-seven complement

The factor four appears in the mixed term of the chart pairing.
-/

noncomputable section
namespace FiniteBorsuk.RealTransfer.System
open MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] primeFact integralBorel residueTopology residueDiscrete digitsMetric

variable (A : System 9)

def perpendicular (b : A.Params) : IntegralSpace := fun i p => (b p).val i

def annihilator (χ : GlobalFrequency) : Set A.Params :=
  {d | ∀ b : A.Params, χ.val (4 * (A.perpendicular b ⬝ᵥ A.perpendicular d)) = 1}

theorem continuous_perpendicular : Continuous A.perpendicular :=
  continuous_pi fun i => continuous_pi fun p =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_apply p))

section Frequency

/-- Precomposition by multiplication is again a finite-level frequency. -/
private def scaleFreq (χ : GlobalFrequency) (a : ScalarRing) : GlobalFrequency :=
  ⟨fun x => χ.val (a*x), by
    obtain ⟨j, b, hb⟩ := χ.prop
    refine ⟨j, fun p => b p * PadicInt.toZModPow j (a p.val), ?_⟩
    funext x
    rw [← hb]
    simp only [evaluateFrequency, phase, Pi.mul_apply, map_mul, mul_assoc]⟩

private theorem scaleFreq_apply {χ : GlobalFrequency} {x y : ScalarRing}
    (h : χ.val x = χ.val y) (z : ScalarRing) : χ.val (x*z) = χ.val (y*z) := by
  have he : scaleFreq χ x = scaleFreq χ y :=
    frequency_ext (by simpa only [scaleFreq, mul_one])
  exact congrArg (fun ψ : GlobalFrequency => ψ.val z) he

private theorem dual_add (χ : GlobalFrequency) (x y : ScalarRing) :
    χ.val (x+y) = χ.val x * χ.val y := by
  obtain ⟨j, b, hb⟩ := χ.prop
  rw [← hb]
  simp only [evaluateFrequency, phase, Pi.add_apply, map_add, mul_add, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

private theorem dual_zero (χ : GlobalFrequency) : χ.val 0 = 1 := by
  obtain ⟨j, b, hb⟩ := χ.prop
  rw [← hb]
  simp [evaluateFrequency, phase, AddChar.map_zero_eq_one]

private theorem dual_ne (χ : GlobalFrequency) (x : ScalarRing) : χ.val x ≠ 0 := by
  intro h
  have he := dual_add χ x (-x)
  rw [add_neg_cancel, dual_zero, h, zero_mul] at he
  exact one_ne_zero he

private theorem dual_nat (χ : GlobalFrequency) (n : ℕ) :
    χ.val (n : ScalarRing) = χ.val 1 ^ n := by
  induction n with
  | zero => simp [dual_zero]
  | succ n ih => rw [Nat.cast_succ, dual_add, ih, pow_succ]

private theorem dual_pow (χ : GlobalFrequency) (x : ScalarRing) :
    χ.val x ^ denominator χ = 1 := by
  have he : χ.val (denominator χ : ScalarRing) = χ.val 0 := by
    rw [dual_nat, dual_zero]
    exact pow_orderOf_eq_one _
  have h := scaleFreq_apply he x
  rw [zero_mul, dual_zero, mul_comm] at h
  have ht := dual_nat (scaleFreq χ x) (denominator χ)
  simp only [scaleFreq, mul_one] at ht
  exact ht.symm.trans h

private theorem denominator_scale (χ : GlobalFrequency) :
    denominator χ ≤ 4 * denominator (scaleFreq χ 4) := by
  have hp := denominator_pos (scaleFreq χ 4)
  apply Nat.le_of_dvd (by positivity)
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul]
  have ht := dual_nat χ 4
  norm_num at ht
  rw [← ht]
  simpa only [denominator, scaleFreq, mul_one] using pow_orderOf_eq_one (χ.val 4)

end Frequency

/-- Simultaneous local projection from the full profinite lattice. -/
private def orthProj (x : IntegralSpace) : A.Params :=
  fun p => (A p).plane.proj (fun i => x i p)

private def coeffU (x : IntegralSpace) : ScalarRing :=
  fun p => (fun i => x i p) ⬝ᵥ (A p).plane.v

private def coeffV (x : IntegralSpace) : ScalarRing :=
  fun p => (fun i => x i p) ⬝ᵥ (A p).plane.u

private theorem orthProj_pairing (x : IntegralSpace) (d : A.Params) :
    A.perpendicular (A.orthProj x) ⬝ᵥ A.perpendicular d = x ⬝ᵥ A.perpendicular d := by
  funext p
  have he : ((A p).plane.proj (fun i => x i p)).val ⬝ᵥ (d p).val =
      (fun i => x i p) ⬝ᵥ (d p).val := by
    have hd := (A p).plane.mem_L.mp (d p).prop
    simp only [Plane.proj, sub_dotProduct, smul_dotProduct,
      dotProduct_comm (A p).plane.u (d p).val, dotProduct_comm (A p).plane.v (d p).val,
      hd.1, hd.2, smul_zero, sub_zero]
  simp only [dotProduct, Finset.sum_apply, Pi.mul_apply]
  exact he

private theorem recover_coord (x : IntegralSpace) (i : Fin 9) :
    x i = A.perpendicular (A.orthProj x) i +
      A.coeffU x * (fun p : Nat.Primes => (A p).plane.u i) +
      A.coeffV x * (fun p : Nat.Primes => (A p).plane.v i) := by
  funext p
  simp only [perpendicular, orthProj, coeffU, coeffV, Plane.proj, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  abel

private theorem test_coord (χ : GlobalFrequency) {d : A.Params} (hd : d ∈ A.annihilator χ)
    (i : Fin 9) : (scaleFreq χ 4).val (A.perpendicular d i) = 1 := by
  have h := hd (A.orthProj (Pi.single i 1))
  rw [A.orthProj_pairing, single_dotProduct, one_mul] at h
  exact h

private def vecNat {r : ℕ} (x : Fin 9 → Fin r) : IntegralSpace :=
  fun i => ((x i).val : ScalarRing)

/-- Two missing coordinates suffice to distinguish all the translates
that hit any one fiber of the annihilator. -/
private theorem distinct_shifts (χ : GlobalFrequency) (d : A.Params)
    {x y : Fin 9 → Fin (denominator (scaleFreq χ 4))}
    (hx : A.orthProj (vecNat x) + d ∈ A.annihilator χ)
    (hy : A.orthProj (vecNat y) + d ∈ A.annihilator χ)
    (hu : (scaleFreq χ 4).val (A.coeffU (vecNat x)) =
      (scaleFreq χ 4).val (A.coeffU (vecNat y)))
    (hv : (scaleFreq χ 4).val (A.coeffV (vecNat x)) =
      (scaleFreq χ 4).val (A.coeffV (vecNat y))) : x = y := by
  let ψ := scaleFreq χ 4
  funext i
  have hp : ψ.val (A.perpendicular (A.orthProj (vecNat x)) i) =
      ψ.val (A.perpendicular (A.orthProj (vecNat y)) i) := by
    have he := (A.test_coord χ hx i).trans (A.test_coord χ hy i).symm
    change ψ.val (A.perpendicular (A.orthProj (vecNat x)) i + A.perpendicular d i) =
      ψ.val (A.perpendicular (A.orthProj (vecNat y)) i + A.perpendicular d i) at he
    rw [dual_add, dual_add] at he
    exact mul_right_cancel₀ (dual_ne ψ _) he
  have he : ψ.val (vecNat x i) = ψ.val (vecNat y i) := by
    rw [A.recover_coord (vecNat x) i, A.recover_coord (vecNat y) i,
      dual_add, dual_add ψ (_ + _) _, dual_add, dual_add ψ (A.perpendicular _ _) _,
      hp, scaleFreq_apply hu, scaleFreq_apply hv]
  change ψ.val ((x i).val : ScalarRing) = ψ.val ((y i).val : ScalarRing) at he
  rw [dual_nat, dual_nat] at he
  exact Fin.ext (pow_injOn_Iio_orderOf (x := ψ.val 1) (x i).isLt (y i).isLt he)

open Polynomial in
private theorem shift_count (χ : GlobalFrequency) (d : A.Params) :
    (Finset.univ.filter (fun x : Fin 9 → Fin (denominator (scaleFreq χ 4)) =>
      A.orthProj (vecNat x) + d ∈ A.annihilator χ)).card ≤
      (denominator (scaleFreq χ 4))^2 := by
  let ψ := scaleFreq χ 4
  let R := nthRootsFinset (denominator ψ) (1 : ℂ)
  have hr : R.card ≤ denominator ψ := by
    unfold R
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have hm (z : ScalarRing) : ψ.val z ∈ R :=
    (mem_nthRootsFinset (denominator_pos ψ) _).mpr (dual_pow ψ z)
  have hb : (R ×ˢ R).card ≤ (denominator ψ)^2 := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hr hr
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x => (ψ.val (A.coeffU (vecNat x)), ψ.val (A.coeffV (vecNat x)))) ?_ ?_) hb
  · exact fun _ _ => Finset.mem_product.mpr ⟨hm _, hm _⟩
  · exact fun _ hx _ hy he => A.distinct_shifts χ d (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2 (Prod.mk.inj he).1 (Prod.mk.inj he).2

variable [MeasurableSpace A.Params] [BorelSpace A.Params]

theorem annihilator_measurable (χ : GlobalFrequency) : MeasurableSet (A.annihilator χ) := by
  have he : A.annihilator χ = ⋂ b : A.Params,
      {d | χ.val (4 * (A.perpendicular b ⬝ᵥ A.perpendicular d)) = 1} := by
    ext d
    simp [annihilator]
  rw [he]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro b
  exact isClosed_eq ((frequency_continuous χ).comp
    (continuous_const.mul (continuous_const.dotProduct A.continuous_perpendicular)))
    continuous_const

private theorem translated_mass {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {E : Set G} (hm : MeasurableSet E) {r : ℕ}
    (shift : (Fin 9 → Fin r) → G)
    (hc : ∀ d : G, (Finset.univ.filter (fun x => shift x + d ∈ E)).card ≤ r^2) :
    (r : ℝ)^9 * μ.real E ≤ (r : ℝ)^2 := by
  let f : G → ℝ := E.indicator 1
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).indicator hm
  let g (x : Fin 9 → Fin r) (d : G) := f (shift x + d)
  have hg (x : Fin 9 → Fin r) (_ : x ∈ Finset.univ) : Integrable (g x) μ :=
    (measurePreserving_add_left μ (shift x)).integrable_comp_of_integrable hi
  have he (x : Fin 9 → Fin r) : (∫ d, g x d ∂μ) = μ.real E :=
    (integral_add_left_eq_self f (shift x)).trans (integral_indicator_one hm)
  have hb (d : G) : (∑ x, g x d) ≤ (r : ℝ)^2 := by
    simp only [g, f, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast hc d
  have ht := integral_mono (integrable_finsetSum _ hg) (integrable_const _) hb
  rw [integral_finsetSum _ hg] at ht
  simpa only [he, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] using ht

/-- Average the translate count over Haar probability. For the character
scaled by four, of order r, at most r² out of r⁹ shifts can contribute at
any parameter. The original character has order at most 4r. -/
theorem annihilator_mass (χ : GlobalFrequency) :
    A.law.real (A.annihilator χ) ≤ (4 / (denominator χ : ℝ)) ^ 7 := by
  let r := denominator (scaleFreq χ 4)
  have ht := translated_mass (r := r) A.law (A.annihilator_measurable χ)
    (fun x => A.orthProj (vecNat x)) (A.shift_count χ)
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (denominator_pos _)
  have hq : (0 : ℝ) < denominator χ := Nat.cast_pos.mpr (denominator_pos χ)
  have hd : (denominator χ : ℝ) ≤ 4 * r := by exact_mod_cast denominator_scale χ
  calc
    _ ≤ (1 / (r : ℝ)) ^ 7 := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (r : ℝ)^2 by positivity)
      rw [mul_left_comm, ← pow_add, mul_one, mul_comm]
      exact ht
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hr hq, one_mul]
      exact hd

end FiniteBorsuk.RealTransfer.System
