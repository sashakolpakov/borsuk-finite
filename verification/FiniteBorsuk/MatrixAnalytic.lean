module

public import FiniteBorsuk.MatrixIndependent
public import FiniteBorsuk.MatrixDensitySlice
public import FiniteBorsuk.MatrixWeights

/-!
# Transfer from the compact Gaussian estimate to incidence-null slices

The incidence law used for sampling can be a normalization of a
restriction to the domain. The local estimates are imposed on the
ambient incidence measure, so they also apply at boundary points.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


variable {k ℓ m r J : ℕ}

abbrev Box (k ℓ : ℕ) := Fin k × Fin ℓ → ℝ

def asMatrix (x : Box k ℓ) : Mat k ℓ := Matrix.of fun i a => x (i,a)

def collision (A : Fin m → Mat k k) (x y : Box k ℓ) : Prop :=
  Forbidden A (asMatrix x) (asMatrix y)

/-- Geometric conditions on one real domain and its incidence law. -/
structure Geometry (A : Fin m → Mat k k) (K : Set (Box k ℓ))
    (κ : Measure (Box k ℓ × Box k ℓ)) : Prop where
  compact : IsCompact K
  row : ∀ x ∈ K, RowBound (asMatrix x)
  mass : 1/2 ≤ (iid (Fin k × Fin ℓ)).real K
  ambient : ∃ Γ : Measure (Box k ℓ × Box k ℓ), IsFiniteMeasure Γ ∧
    DensityBounds volume Γ K (collision A) ∧ Γ.restrict (K ×ˢ K) ≪ κ

variable {A : Fin m → Mat k k} {K : Set (Box k ℓ)}
  {κ : Measure (Box k ℓ × Box k ℓ)}

theorem Geometry.probability (g : Geometry A K κ) : IsProbabilityMeasure (uniform K) := by
  have hn : volume K ≠ 0 := by
    intro h
    have hm := g.mass
    rw [measureReal_def, iid_ac _ h, ENNReal.toReal_zero] at hm
    norm_num at hm
  refine ⟨?_⟩
  rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hn g.compact.measure_lt_top.ne]

theorem Geometry.compact_bound (g : Geometry A K κ) (hr : 0 < r)
    (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    {B : Set (Box k ℓ)} (hb : IsCompact B) (hbk : B ⊆ K)
    (hi : ∀ x ∈ B, ∀ y ∈ B, ¬ collision A x y) :
    (iid (Fin k × Fin ℓ)).real B ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
  have hm : Continuous (asMatrix (k := k) (ℓ := ℓ)) := by unfold asMatrix; fun_prop
  have he : entries ⁻¹' B = asMatrix '' B := by
    ext x
    exact ⟨fun h => ⟨entries x, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  have hu := standard_flat (k := k) (ℓ := ℓ)
  rw [measureReal_def, ← hu.map_eq, Measure.map_apply hu.measurable hb.measurableSet, he]
  apply gaussian_independent hr hs ord (hb.image hm)
  · rintro _ ⟨x, hx, rfl⟩
    exact g.row x (hbk hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hi x hx y hy

theorem Geometry.null_bound (g : Geometry A K κ) (hr : 0 < r)
    (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    {F : Set (Box k ℓ)} (hF : MeasurableSet F) (hz : κ (F ×ˢ F) = 0) :
    (iid (Fin k × Fin ℓ)).real (F ∩ K) ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
  obtain ⟨Γ, hΓ, hd, hac⟩ := g.ambient
  have he : Γ ((F ∩ K) ×ˢ (F ∩ K)) = 0 := by
    have hn := hac hz
    rw [Measure.restrict_apply (hF.prod hF), Set.prod_inter_prod] at hn
    exact hn
  exact hd.bound (iid_ac _) g.compact
    (fun B hB hc hi => g.compact_bound hr hs ord hc hB hi)
    (hF.inter g.compact.measurableSet) Set.inter_subset_right he

theorem Geometry.weighted (g : Geometry A K κ) (hr : 0 < r)
    (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    {F : Set (Box k ℓ)} (hF : MeasurableSet F) (hz : κ (F ×ˢ F) = 0) :
    (∫ x in F, boxGaussian x ∂uniform K) ≤
      2 * exp (-(rate * ((r:ℝ) * ℓ))) * ∫ x, boxGaussian x ∂uniform K := by
  obtain ⟨C, hc, he⟩ := uniform_weighted K g.compact.measurableSet
  have hu := he Set.univ MeasurableSet.univ
  rw [Set.univ_inter, setIntegral_univ] at hu
  rw [he F hF, hu]
  have hp := g.null_bound hr hs ord hF hz
  refine (mul_le_mul_of_nonneg_left hp hc).trans ?_
  have hh := g.mass
  calc
    _ = 2 * exp (-(rate * ((r:ℝ) * ℓ))) * (C * (1/2)) := by ring
    _ ≤ _ := by gcongr

end FiniteBorsuk.MatrixModel.Gauss
