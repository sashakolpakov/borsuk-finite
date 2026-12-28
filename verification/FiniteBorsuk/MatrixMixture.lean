module

public import FiniteBorsuk.MatrixMajor
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Domination by a uniform mixture

A good increment preserves the entire compact arithmetic law. The other
increments may have arbitrary laws. Their only cost is the reciprocal
of the proportion of good increments. The real coordinate can incur
a separate domination factor.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {A X I R Y : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSpace R] [MeasurableSpace Y]

theorem dominated_prod_map {α : Measure A} [IsProbabilityMeasure α]
    {ν : Measure R} [IsProbabilityMeasure ν] {σ : Measure X} [IsProbabilityMeasure σ]
    {τ : Measure X} {m : Measure Y} {c : ℝ≥0∞}
    {f : A × X → Y} {g : X × R → X} {a : A → A}
    (hf : MeasurePreserving f (α.prod τ) m)
    (ha : MeasurePreserving a α α) (hg : Measurable g)
    (hc : τ ≤ c • (σ.prod ν).map g) :
    m ≤ c • (α.prod (σ.prod ν)).map (fun p => f (a p.1, g p.2)) := by
  have hq : MeasurePreserving g (σ.prod ν) ((σ.prod ν).map g) := ⟨hg,rfl⟩
  have H := Measure.prod_mono (le_refl α) hc
  have h := Measure.map_mono H hf.measurable
  rw [hf.map_eq, Measure.prod_smul_right, Measure.map_smul _ hf.measurable.aemeasurable,
    ← (ha.prod hq).map_eq, Measure.map_map hf.measurable (ha.prod hq).measurable] at h
  exact h

variable [Fintype I] [MeasurableSingletonClass I] [Nonempty I]
  (α : Measure A) (σ : Measure X) (ν : Measure R)
  [IsProbabilityMeasure α] [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass I] [Nonempty I] in
private theorem reorder :
    MeasurePreserving (fun z : I × A × X × R => ((z.2.1,z.2.2.1), z.1, z.2.2.2))
      ((uniform I).prod (α.prod (σ.prod ν))) (source (α.prod σ) ν I) := by
  have hs : MeasurePreserving Prod.swap ((uniform I).prod (α.prod σ))
      ((α.prod σ).prod (uniform I)) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc (α.prod σ) (uniform I) ν).comp
    ((hs.prod (MeasurePreserving.id ν)).comp
      (((measurePreserving_prodAssoc (uniform I) (α.prod σ) ν).symm MeasurableEquiv.prodAssoc).comp
        ((MeasurePreserving.id (uniform I)).prod
          ((measurePreserving_prodAssoc α σ ν).symm MeasurableEquiv.prodAssoc))))

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem sum_bound (P : I → Prop) (D : ℕ) (hD : Fintype.card I ≤ D * Fintype.card {i // P i})
    (c a : ℝ≥0∞) (f : I → ℝ≥0∞) (hp : ∀ i, P i → a ≤ c * f i) :
    a ≤ D * c * ((Fintype.card I : ℝ≥0∞)⁻¹ * ∑ i, f i) := by
  let n : ℝ≥0∞ := Fintype.card I
  have h0 : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  have h1 : n ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : (Fintype.card {i // P i} : ℝ≥0∞) * a ≤ c * ∑ i, f i := by
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    refine (Finset.sum_le_sum (s := Finset.univ.filter P)
      (fun i hi => hp i (Finset.mem_filter.mp hi).2)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => zero_le)
  calc
    a = n⁻¹ * (n * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 h1, one_mul]
    _ ≤ n⁻¹ * ((D * (Fintype.card {i // P i} : ℝ≥0∞)) * a) := by
      have h : n ≤ D * (Fintype.card {i // P i} : ℝ≥0∞) := by unfold n; exact_mod_cast hD
      gcongr
    _ ≤ n⁻¹ * (D * (c * ∑ i, f i)) := by rw [mul_assoc (D:ℝ≥0∞)]; gcongr
    _ = _ := by unfold n; ac_rfl

theorem mixture_domination (P : I → Prop) {D : ℕ}
    (hD : Fintype.card I ≤ D * Fintype.card {i // P i})
    (f : (A × X) × I × R → Y) (hf : Measurable f)
    {m : Measure Y} {c : ℝ}
    (hp : ∀ i, P i → m ≤ ENNReal.ofReal c •
      (α.prod (σ.prod ν)).map (fun p => f ((p.1,p.2.1),i,p.2.2))) :
    m ≤ ENNReal.ofReal (D*c) • (source (α.prod σ) ν I).map f := by
  apply Measure.le_iff.2
  intro s hs
  have hr := reorder (I := I) α σ ν
  rw [Measure.smul_apply, Measure.map_apply hf hs, ← hr.measure_preimage (hf hs).nullMeasurableSet,
    Measure.prod_apply (hr.measurable (hf hs)), uniform, lintegral_smul_measure,
    lintegral_count, tsum_fintype, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp only [smul_eq_mul]
  apply sum_bound P D hD
  intro i hi
  have h := (hp i hi) s
  have hm : Measurable (fun p : A × X × R => f ((p.1,p.2.1),i,p.2.2)) := by fun_prop
  rw [Measure.smul_apply, Measure.map_apply hm hs, smul_eq_mul] at h
  exact h

end FiniteBorsuk.MatrixModel.Pivot
