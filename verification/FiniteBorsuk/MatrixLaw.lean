module

public import FiniteBorsuk.MatrixMajor
public import FiniteBorsuk.Selection

/-!
# Second-limit bound for marked matrix laws

It suffices to dominate the unmarked law by rectangular coordinates
with bounded density. Marking can be arbitrary and needs no product
structure. We pull each selected measure back to its own set of active
coordinates, so the two pivot rows may be different.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open FiniteBorsuk.Transfer
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Pivot

section Density

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  {η : Measure Y} [IsFiniteMeasure η] {ν : Measure Z} [IsProbabilityMeasure ν]
  {C : ℝ}

private theorem dominated_pull (hC : 0 ≤ C) {π : Z → Y} (hπ : Measurable π)
    (hdom : η ≤ ENNReal.ofReal C • ν.map π) :
    ∃ w : Z → ℂ, Measurable w ∧ (∀ x, ‖w x‖ ≤ 1) ∧
      ∀ g : Y → ℂ, Measurable g →
      (∫ y, g y ∂η) = C * ∫ x, w x * g (π x) ∂ν := by
  let ρ := ENNReal.ofReal C • ν.map π
  have hρ : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    unfold ρ
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let d := η.rnDeriv ρ
  let b (y : Y) := min (d y).toReal 1
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := hd.ennreal_toReal.min measurable_const
  refine ⟨fun x => (b (π x) : ℂ), Complex.continuous_ofReal.measurable.comp (hb.comp hπ), fun x => ?_, fun g hg => ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg zero_le_one)]
    exact min_le_right _ _
  · have hle : ∀ᵐ y ∂ρ, d y ≤ 1 := Measure.rnDeriv_le_one_of_le hdom
    have he := Measure.withDensity_rnDeriv_eq η ρ (Measure.absolutelyContinuous_of_le hdom)
    have hm : (∫ y, g y ∂η) = ∫ y, (b y : ℂ) * g y ∂ρ := by
      rw [← he, integral_withDensity_eq_integral_toReal_smul hd
        (hle.mono fun _ hy => hy.trans_lt ENNReal.one_lt_top)]
      refine integral_congr_ae (hle.mono fun y hy => ?_)
      have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top hy
      rw [ENNReal.toReal_one] at h₁
      dsimp only
      rw [Complex.real_smul, show b y = (d y).toReal from min_eq_left h₁]
    rw [hm]
    unfold ρ
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC, Complex.real_smul,
      integral_map (f := fun y => (b y : ℂ) * g y) hπ.aemeasurable ((Complex.continuous_ofReal.measurable.comp hb).mul hg).aestronglyMeasurable]

private theorem dominated_pair (hC : 0 ≤ C) {π ψ : Z → Y}
    (hπ : Measurable π) (hψ : Measurable ψ)
    (hl : η ≤ ENNReal.ofReal C • ν.map π) (hr : η ≤ ENNReal.ofReal C • ν.map ψ)
    (W : Y × Y → ℂ) (hW : Measurable W) (hW₁ : ∀ p, ‖W p‖ ≤ 1) :
    ∃ u v : Z → ℂ, Measurable u ∧ Measurable v ∧ (∀ x, ‖u x‖ ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
      (∫ p, W p ∂η.prod η) =
        (C : ℂ)^2 * ∫ p, u p.1 * (v p.2 * W (π p.1, ψ p.2)) ∂ν.prod ν := by
  obtain ⟨u, hu, nu, heu⟩ := dominated_pull hC hπ hl
  obtain ⟨v, hv, nv, hev⟩ := dominated_pull hC hψ hr
  refine ⟨u, v, hu, hv, nu, nv, ?_⟩
  have hi := Integrable.of_bound (μ := η.prod η) hW.aestronglyMeasurable 1
    (Eventually.of_forall hW₁)
  let f (p : Z × Z) := u p.1 * (v p.2 * W (π p.1, ψ p.2))
  have hf : Measurable f := (hu.comp measurable_fst).mul
    ((hv.comp measurable_snd).mul (hW.comp ((hπ.comp measurable_fst).prodMk
      (hψ.comp measurable_snd))))
  have hj : Integrable f (ν.prod ν) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    simp only [f, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (nu _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (nv _)).trans (hW₁ _))
  have hm : Measurable fun y => ∫ y', W (y,y') ∂η :=
    (StronglyMeasurable.integral_prod_right (f := fun y y' => W (y,y'))
      hW.stronglyMeasurable).measurable
  rw [integral_prod _ hi, heu _ hm, integral_prod _ hj, sq, mul_assoc]
  apply congrArg ((C : ℂ) * ·)
  rw [← integral_const_mul (C : ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [f]
  rw [hev (fun y' => W (π x,y')) (hW.comp (measurable_const.prodMk measurable_id)), integral_const_mul]
  ring

attribute [local instance] boolMetric

private theorem pair_selected_wave [MetricSpace Y] [CompactSpace Y] [BorelSpace Y]
    {T : Type*} (K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ)
    (P : ProbabilityMeasure (Y × Bool)) (t : T) (W : Y × Y → ℂ) (hW : Measurable W)
    (hW₁ : ∀ p, ‖W p‖ ≤ 1)
    (he : ∀ p, K t p = if p.1.2 = true ∧ p.2.2 = true then (W (p.1.1,p.2.1)).re else 0) :
    pair K P t = (∫ p, W p ∂(selected P).prod (selected P)).re := by
  let B := {a : Y × Bool | a.2 = true}
  have hb : MeasurableSet B := measurable_snd (measurableSet_singleton true)
  have hp : MeasurePreserving Prod.fst ((P : Measure (Y × Bool)).restrict B)
      (selected P) := ⟨measurable_fst, rfl⟩
  have hpp := hp.prod hp
  rw [Measure.prod_restrict] at hpp
  have hi := Integrable.of_bound (μ := (selected P).prod (selected P))
    hW.aestronglyMeasurable 1 (Eventually.of_forall hW₁)
  have hm : Measurable (fun p => (W p).re) := Complex.continuous_re.measurable.comp hW
  have hre : (∫ p, (W p).re ∂(selected P).prod (selected P)) =
      (∫ p, W p ∂(selected P).prod (selected P)).re := integral_re hi
  rw [← hre, ← hpp.map_eq,
    integral_map hpp.measurable.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator (hb.prod hb)]
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [he, Set.indicator_apply, Set.mem_prod, B, Set.mem_ofPred_eq, Prod.map]

end Density


attribute [local instance] boolMetric

variable {k ℓ h D b q : ℕ} {A : Equations k h}
  {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {E : Set (Row ℓ)} {μ : Measure (Row ℓ)} [IsProbabilityMeasure μ]
  {K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}
  {C : ℝ}

/-- Two coordinate maps for a level law at a fixed frequency.
They may use different active rows, with the same free middle block.
The constant C allows restriction of a box law to the compact domain. -/
structure Coordinates (A : Equations k h) (b q : ℕ) [NeZero q]
    (μ : Measure (Row ℓ)) (C : ℝ) (m : ProbabilityMeasure Y)
    (z : Spectrum h) (W : Y × Y → ℂ) (r s : Fin k) where
  S : Type
  [meas : MeasurableSpace S]
  α : ProbabilityMeasure S
  left : Input S k ℓ b q → Y
  right : Input S k ℓ b q → Y
  ml : Measurable left
  mr : Measurable right
  dl : (m : Measure Y) ≤ ENNReal.ofReal C •
    (source (α : Measure S) μ (Columns b k q)).map left
  dr : (m : Measure Y) ≤ ENNReal.ofReal C •
    (source (α : Measure S) μ (Columns b k q)).map right
  H : ModSq b q
  unit : IsUnit H
  X : S → Mat k ℓ
  Y₀ : S → Mat k ℓ
  P : S → Middle k b q
  Q : S → Middle k b q
  L : S → S → Columns b k q → ModSq k q
  R : S → S → Columns b k q → ModSq k q
  formula : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∀ a c i j, W (left (a,i,x), right (c,j,y)) =
    wave (slicePair (pencil (realFamily A) z.2) (X a) (Y₀ c) r s x y) *
      arithmeticPhase A z.1 (shifted H (P a) (Q c) (L a c) (R a c) i j)

attribute [instance] Coordinates.meas

def major (E : Set (Row ℓ)) (D b : ℕ) (C : ℝ) (z : Spectrum h) :=
  C^2 * tensorMajor E D b z

theorem major_integrable (hℓ : 2*h < ℓ) (hb : 2*(h+1) < b) :
    Integrable (major E D b C) (spectral h) :=
  (tensorMajor_integrable hℓ hb).const_mul _

theorem coordinates_major [NeZero q] (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E) (hC : 0 ≤ C)
    (z : Spectrum h) (hq : q = commonDen z.1)
    (W : Y × Y → ℂ) (hW : Measurable W) (hW₁ : ∀ p, ‖W p‖ ≤ 1)
    (he : ∀ p, K z p = if p.1.2 = true ∧ p.2.2 = true then (W (p.1.1,p.2.1)).re else 0)
    {r s : Fin k} (ht : ‖z.2‖ ≤ |pencil (realFamily A) z.2 r s|)
    (P : ProbabilityMeasure (Y × Bool)) {m : ProbabilityMeasure Y} (hm : P.map Prod.fst = m)
    (Z : Coordinates A b q μ C m z W r s) :
    ‖pair K P z‖ ≤ major E D b C z := by
  let ν := source (Z.α : Measure Z.S) μ (Columns b k q)
  have hP : selected P ≤ (m : Measure Y) := hm ▸ selected_le P
  obtain ⟨u,v,hu,hv,nu,nv,hpair⟩ := dominated_pair (ν := ν) hC Z.ml Z.mr
    (hP.trans Z.dl) (hP.trans Z.dr) W hW hW₁
  let f (p : Input Z.S k ℓ b q × Input Z.S k ℓ b q) :=
    u p.1 * (v p.2 * W (Z.left p.1, Z.right p.2))
  have hf : Measurable f := (hu.comp measurable_fst).mul
    ((hv.comp measurable_snd).mul (hW.comp ((Z.ml.comp measurable_fst).prodMk
      (Z.mr.comp measurable_snd))))
  have hfb (p) : ‖f p‖ ≤ 1 := by
    simp only [f, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (nu _)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (nv _)).trans (hW₁ _))
  rw [pair_selected_wave K P z W hW hW₁ he, hpair, Real.norm_eq_abs]
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC, major]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine product_major (Z.α : Measure Z.S) hp hD hE hpos hfin hμ z hq Z.X Z.Y₀ r s ht
    Z.H Z.unit Z.P Z.Q Z.L Z.R (fun a i x => u (a,i,x)) (fun c j y => v (c,j,y))
    (fun a i => hu.comp (by fun_prop)) (fun c j => hv.comp (by fun_prop))
    (fun _ _ _ => nu _) (fun _ _ _ => nv _) f hf hfb ?_
  filter_upwards [Z.formula] with y hy
  filter_upwards [hy] with x hx
  intro a c i j
  dsimp only [f]
  rw [hx]
  ring


/-- Data of the unmarked laws, independent of any choice of marks.
The auxiliary probability space can depend on the congruence precision,
the denominator and the active rows. -/
structure LevelLaws (A : Equations k h) (b : ℕ) (μ : Measure (Row ℓ)) (C : ℝ)
    (level : ℕ → ProbabilityMeasure Y)
    (K : Spectrum h → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ) where
  W : Spectrum h → Y × Y → ℂ
  measurable : Measurable (Function.uncurry W)
  bounded : ∀ z p, ‖W z p‖ ≤ 1
  marked : ∀ z p, K z p = if p.1.2 = true ∧ p.2.2 = true then
    (W z (p.1.1,p.2.1)).re else 0
  coordinates : ∀ j z q [NeZero q], q = commonDen z.1 → ∀ r s,
    Nonempty (Coordinates A b q μ C (level j) z (W z) r s)

variable {level : ℕ → ProbabilityMeasure Y}

omit [BorelSpace Y] [IsProbabilityMeasure μ] in
theorem LevelLaws.pair_measurable (M : LevelLaws A b μ C level K)
    (P : ProbabilityMeasure (Y × Bool)) : Measurable (pair K P) := by
  have hm : Measurable (Function.uncurry (fun z p => K z p)) := by
    change Measurable (fun t : Spectrum h × ((Y × Bool) × (Y × Bool)) => K t.1 t.2)
    simp_rw [M.marked]
    apply Measurable.ite
    · exact (measurable_snd.fst.snd (measurableSet_singleton true)).inter
        (measurable_snd.snd.snd (measurableSet_singleton true))
    · exact Complex.continuous_re.measurable.comp
        (M.measurable.comp (measurable_fst.prodMk
          (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)))
    · exact measurable_const
  exact (StronglyMeasurable.integral_prod_right
    (ν := (P.prod P : Measure ((Y × Bool) × (Y × Bool))))
    (f := fun z p => K z p) hm.stronglyMeasurable).measurable

/-- The second-limit hypothesis of the arc transfer, uniform in j. -/
theorem LevelLaws.major_bound (M : LevelLaws A b μ C level K)
    (hh : 0 < h) (hp : Pivots (realFamily A) D) (hD : 0 < D)
    (hE : MeasurableSet E) (hpos : volume E ≠ 0) (hfin : volume E ≠ ⊤)
    (hμ : μ = (volume E)⁻¹ • volume.restrict E) (hC : 0 ≤ C)
    (j : ℕ) (P : ProbabilityMeasure (Y × Bool)) (hm : P.map Prod.fst = level j) :
    AEStronglyMeasurable (pair K P) (spectral h) ∧
      ∀ᵐ z ∂spectral h, ‖pair K P z‖ ≤ major E D b C z := by
  refine ⟨(M.pair_measurable P).aestronglyMeasurable, Eventually.of_forall fun z => ?_⟩
  let : NeZero (commonDen z.1) := ⟨(commonDen_pos _).ne'⟩
  obtain ⟨r,s,ht⟩ := large_entry hh hp hD z.2
  obtain ⟨Z⟩ := M.coordinates j z (commonDen z.1) rfl r s
  exact coordinates_major hp hD hE hpos hfin hμ hC z rfl (M.W z)
    (M.measurable.comp (measurable_const.prodMk measurable_id)) (M.bounded z)
    (M.marked z) ht P hm Z

end FiniteBorsuk.MatrixModel.Pivot
