module

public import FiniteBorsuk.MatrixGauss
public import FiniteBorsuk.MatrixCoordinates
public import FiniteBorsuk.MatrixCauchyNormal
public import FiniteBorsuk.MatrixHeatMatrix
public import FiniteBorsuk.MatrixDetSpectrum
public import FiniteBorsuk.MatrixQuadratic

/-!
# A Gaussian independent set bound for matrix pairings

Only the spectral condition on the span is needed from the choice
of matrix family. No Fourier, Taylor or probabilistic estimate is
assumed. The dimension of the span need not equal the generator count.
-/

@[expose] public noncomputable section

open MeasureTheory Real Filter Topology

namespace FiniteBorsuk.MatrixModel.Gauss


variable {k ℓ m r J : ℕ}

/-- The sum of the first r squared singular values is at most half
the squared Frobenius norm, uniformly on the span. -/
def Spread (A : Fin m → Mat k k) (r : ℕ) : Prop :=
  ∀ W ∈ Submodule.span ℝ (Set.range A),
    2 * (∑ i ∈ Finset.univ.filter (fun i => i.val < r), svSq W i) ≤
      ∑ i, ∑ j, W i j ^ 2

/-- An explicit exponential bound on the *actual* product Gaussian
measure of every compact independent family in the row domain. -/
theorem gaussian_independent {A : Fin m → Mat k k} (hr : 0 < r)
    (hs : Spread A r) (ord : ∀ h ≤ m, Orders h (r*ℓ) J)
    {K : Set (Mat k ℓ)} (hK : IsCompact K) (hrow : ∀ x ∈ K, RowBound x)
    (hi : ∀ x ∈ K, ∀ y ∈ K, ¬ Forbidden A x y) :
    (standard k ℓ).real K ≤ exp (-(rate * ((r:ℝ) * ℓ))) := by
  let D := frame A hr
  let μ := standard k ℓ
  let ν := (μ.restrict K).prod (μ.restrict K)
  have hm : MeasurableSet K := hK.measurableSet
  have hZ : Measurable (D.Z (ℓ := ℓ)) := by
    apply Measurable.of_eval
    intro i
    simp only [Frame.Z, pairing_eq, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  obtain ⟨a, ha, hg⟩ := D.gap hK hi
  have hgap : ∀ᵐ p ∂ν, a ≤ ∑ i, D.Z p i ^ 2 := by
    unfold ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hm.prod hm)] with p hp
    exact hg p hp
  have hspec : ∀ v, Spectrum (Fintype.card (Fin k)) r ℓ (∑ i, v i ^ 2)
      (phase ν D.Z v) := by
    intro v
    apply spectrum_of_matrix (D.T v) (D.size v)
    · exact (hs _ (D.mem v)).trans_eq (D.size v)
    · exact standard_det_bound hm D.Z v (D.T v) (fun p => D.eval p.1 p.2 v)
        (standard_det_sq _)
  have hmg := standard_restricted K hm hrow D.Z hZ D.T (r:ℝ)
    (fun v => (D.size v).le) D.eval
  have hp := pair_decay ν D.Z hZ ha hgap hr (ord _ D.bound) hspec hmg
  apply unpair (ord _ D.bound)
  simpa only [ν, μ, Measure.prod_restrict, measureReal_restrict_apply_univ,
    measureReal_prod_prod] using hp

theorem eventual_independent {q : ℕ} (hq : 1 ≤ q) :
    ∀ᶠ t : ℕ in atTop,
      ∀ {k m : ℕ}, m ≤ cols q t →
      ∀ A : Fin m → Mat k k, Spread A (svCount q t) →
      ∀ K : Set (Mat k (cols q t)), IsCompact K → (∀ x ∈ K, RowBound x) →
        (∀ x ∈ K, ∀ y ∈ K, ¬ Forbidden A x y) →
        (standard k (cols q t)).real K ≤ exp (-(rate * ((svCount q t:ℝ) * cols q t))) := by
  filter_upwards [eventual_orders hq] with t ht
  intro k m hm A hs K hK hrow hi
  have hr : 0 < svCount q t :=
    Nat.floor_pos.mpr (one_le_pow₀ (svBase_gt hq).le)
  exact gaussian_independent hr hs (fun h hle => ht h (hle.trans hm)) hK hrow hi

end FiniteBorsuk.MatrixModel.Gauss
