module

public import FiniteBorsuk.MatrixAnalytic

/-!
# Weighted independence from the density points of positive level sets

Outside one null set, every point is a density point of each of the
countably many superlevel sets at thresholds 1/(n+1) to which it
belongs. Any two points in the positive support share such a level.
This gives compact independent subsets of arbitrarily close Gaussian
mass without introducing an incidence measure.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Set
open scoped ENNReal

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ m r J : ℕ}

private theorem support_bound (A : Fin m → Mat k k) (K : Set (Box k ℓ))
    (hc : IsCompact K) (hrow : ∀ x ∈ K, RowBound (asMatrix x))
    (hr : 0 < r) (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    (f : Box k ℓ → ℝ) (hm : Measurable f)
    (hi : ∀ θ : ℝ, 0 < θ → ∀ x ∈ {z ∈ K | θ ≤ f z}, ∀ y ∈ {z ∈ K | θ ≤ f z},
      DensityOne volume {z ∈ K | θ ≤ f z} x → DensityOne volume {z ∈ K | θ ≤ f z} y →
        ¬ collision A x y) :
    (iid (Fin k × Fin ℓ)).real ({x | 0 < f x} ∩ K) ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
  let F := {x | 0 < f x} ∩ K
  let S (n : ℕ) := {x ∈ K | 1 / (n+1 : ℝ) ≤ f x}
  let ok (x : Box k ℓ) := ∀ n, x ∈ S n → DensityOne volume (S n) x
  have hok : ∀ᵐ x ∂volume, ok x := ae_all_iff.mpr fun n =>
    ae_densityOne volume (hc.measurableSet.inter (measurableSet_le measurable_const hm))
  let ν := iid (Fin k × Fin ℓ)
  let bad := {x | ¬ ok x}
  let W := toMeasurable ν bad
  have hw : ν W = 0 := (measure_toMeasurable bad).trans (iid_ac _ (ae_iff.mp hok))
  have hF : MeasurableSet F := (measurableSet_lt measurable_const hm).inter hc.measurableSet
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨B,hB,hcB,ha⟩ := (hF.diff (measurableSet_toMeasurable ν bad)).exists_isCompact_lt_add
    (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr hε).ne'
  have hgood (x) (hx : x ∈ B) : ok x :=
    not_not.mp fun hh => (hB hx).2 (subset_toMeasurable ν bad hh)
  have hind : ∀ x ∈ B, ∀ y ∈ B, ¬ collision A x y := by
    intro x hx y hy
    have hmin : 0 < min (f x) (f y) := lt_min (hB hx).1.1 (hB hy).1.1
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hmin
    have hx' : x ∈ S n := ⟨(hB hx).1.2, (lt_min_iff.mp hn).1.le⟩
    have hy' : y ∈ S n := ⟨(hB hy).1.2, (lt_min_iff.mp hn).2.le⟩
    exact hi (1 / (n + 1 : ℝ)) (by positivity) x hx' y hy'
      (hgood x hx n hx') (hgood y hy n hy')
  have hcap : ν.real B ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
    have hc' : Continuous (asMatrix (k := k) (ℓ := ℓ)) := by unfold asMatrix; fun_prop
    have he : entries ⁻¹' B = asMatrix '' B := by
      ext x
      exact ⟨fun h => ⟨entries x, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    have hu := standard_flat (k := k) (ℓ := ℓ)
    unfold ν
    rw [measureReal_def, ← hu.map_eq, Measure.map_apply hu.measurable hcB.measurableSet, he]
    apply gaussian_independent hr hs ord (hcB.image hc')
    · rintro _ ⟨x, hx, rfl⟩
      exact hrow x (hB hx).1.2
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact hind x hx y hy
  rw [measure_sdiff_null hw] at ha
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hcB.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩) ha.le
  rw [ENNReal.toReal_add hcB.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at h
  exact h.trans (add_le_add_left hcap _)

/-- The Gaussian cap for a measurable selection whose positive level
sets avoid collisions at pairs of density points. -/
theorem weighted_cap (A : Fin m → Mat k k) (K : Set (Box k ℓ))
    (hc : IsCompact K) (hrow : ∀ x ∈ K, RowBound (asMatrix x))
    (hmass : 1/2 ≤ (iid (Fin k × Fin ℓ)).real K)
    (hr : 0 < r) (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    (f : Box k ℓ → ℝ) (hm : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 1)
    (hi : ∀ θ : ℝ, 0 < θ → ∀ x ∈ {z ∈ K | θ ≤ f z}, ∀ y ∈ {z ∈ K | θ ≤ f z},
      DensityOne volume {z ∈ K | θ ≤ f z} x → DensityOne volume {z ∈ K | θ ≤ f z} y →
        ¬ collision A x y) :
    (∫ x, f x * boxGaussian x ∂uniform K) ≤
      2 * exp (-(rate * ((r:ℝ) * ℓ))) * ∫ x, boxGaussian x ∂uniform K := by
  let F := {x | 0 < f x}
  have hF : MeasurableSet F := measurableSet_lt measurable_const hm
  have hpos (x : Box k ℓ) : 0 ≤ boxGaussian x := by rw [boxGaussian_eq]; exact (exp_pos _).le
  refine le_trans (b := ∫ x in F, boxGaussian x ∂uniform K) ?_ ?_
  · rw [← integral_indicator hF,uniform,integral_smul_measure,integral_smul_measure]
    simp only [smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have hw : Integrable boxGaussian (volume.restrict K) := by
      have hcont : Continuous (boxGaussian (k := k) (ℓ := ℓ)) := by
        simp_rw [show boxGaussian (k := k) (ℓ := ℓ) = _ from funext boxGaussian_eq]
        fun_prop
      exact hcont.continuousOn.integrableOn_compact hc
    have hfw : Integrable (fun x => f x * boxGaussian x) (volume.restrict K) := by
      apply hw.mono' (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      filter_upwards with x
      rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_nonneg (mul_nonneg (hb x).1 (hpos x))]
      exact mul_le_of_le_one_left (hpos x) (hb x).2
    apply integral_mono hfw (hw.indicator hF)
    intro x
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (hpos x) (hb x).2
    · rw [indicator_of_notMem hx]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) (hpos x)
  obtain ⟨C,hC,he⟩ := uniform_weighted K hc.measurableSet
  have hu := he Set.univ MeasurableSet.univ
  rw [Set.univ_inter, setIntegral_univ] at hu
  rw [he F hF, hu]
  have hp := support_bound A K hc hrow hr hs ord f hm hi
  refine (mul_le_mul_of_nonneg_left hp hC).trans ?_
  calc
    _ = 2 * exp (-(rate * ((r:ℝ) * ℓ))) * (C * (1/2)) := by ring
    _ ≤ _ := by gcongr

end FiniteBorsuk.MatrixModel.Gauss
