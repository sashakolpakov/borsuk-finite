module

public import FiniteBorsuk.MatrixPivot
public import FiniteBorsuk.MatrixMask
public import FiniteBorsuk.MatrixFrequency

/-!
# The matrix estimate for arbitrary selections of a grid

Scale the Y grid by the common pivot D, embed both grids into one
larger box, and fill the unused positions with zeros. Dividing every
basis matrix by D leaves the phase unchanged and makes each pivot one.
Consequently one can dissect the original torus coordinates with the
same scalar masks as in the one-equation case.
-/

@[expose] public noncomputable section

open Real Matrix MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Pivot

variable {k ℓ n h N D : ℕ} {S U : Finset ℤ}
    {A : Fin h → Mat k k} {R B : ℝ}

/-- An empirical average, normalized by the size of the whole grid
even when the selected sublist is empty. -/
def empirical (g : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) (T : Mat k k) : ℂ :=
  ((n : ℂ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ s, wave (pairing T (asReal (g i)) (asReal (g j)))

private def weights (g : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) (N : ℕ)
    (x : Box S k ℓ) : ℂ :=
  if x ∈ s.map g then (((N : ℝ) ^ (k*ℓ) / n : ℝ) : ℂ) else 0

private theorem weights_bound (g : Fin n ↪ Box S k ℓ) (s : Finset (Fin n))
    (hB : 0 ≤ B) (hsize : (N : ℝ) ^ (k*ℓ) / n ≤ B) (x : Box S k ℓ) :
    ‖weights g s N x‖ ≤ B := by
  unfold weights
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hsize
  · rwa [norm_zero]

private theorem boxSum_weights (a b : Fin n ↪ Box S k ℓ)
    (s : Finset (Fin n)) (hN : 0 < N) (T : Mat k k) :
    boxSum N (weights a s N) (weights b s N) T =
      ((n : ℂ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ s, wave (pairing T (asReal (a i)) (asReal (b j))) := by
  let F (x y : Box S k ℓ) := weights a s N x * weights b s N y *
    wave (pairing T (asReal x) (asReal y))
  have hs : (∑ x, ∑ y, F x y) = ∑ x ∈ s.map a, ∑ y ∈ s.map b, F x y := by
    symm
    trans ∑ x ∈ s.map a, ∑ y, F x y
    · exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by simp only [F, weights, ite_eq_right hy, mul_zero, zero_mul]
    · exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp only [F, weights, ite_eq_right hx, zero_mul, Finset.sum_const_zero]
  change (∑ x, ∑ y, F x y) / (N : ℂ) ^ (2*(k*ℓ)) = _
  rw [hs]
  simp only [Finset.sum_map, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [F, weights, ite_eq_left (Finset.mem_map_of_mem a hi), ite_eq_left (Finset.mem_map_of_mem b hj)]
  push_cast
  rw [div_eq_mul_inv _ (n : ℂ)]
  field_simp
  ring

private def larger (S : Finset ℤ) (D : ℕ) := S ∪ S.image (fun x => (D : ℤ) * x)

private theorem larger_bound (hD : 0 < D) (hR : 0 ≤ R)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N) (i : ℤ) (hi : i ∈ larger S D) :
    |(i : ℝ)| ≤ (D : ℝ) * R * N := by
  rw [mul_assoc]
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (hbox i hi).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hbox _ hj) (Nat.cast_nonneg _)

private def scale (g : Fin n ↪ Box S k ℓ) (c : ℕ) (hc : 0 < c)
    (hm : ∀ i ∈ S, (c : ℤ) * i ∈ U) :
    Fin n ↪ Box U k ℓ where
  toFun i r t := ⟨c * (g i r t : ℤ), hm _ (g i r t).prop⟩
  inj' := by
    intro i j he
    apply g.injective
    funext r t
    apply Subtype.ext
    exact mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
      (congrArg Subtype.val (congrFun (congrFun he r) t))

private theorem asReal_scale (g : Fin n ↪ Box S k ℓ) (c : ℕ) (hc : 0 < c)
    (hm : ∀ i ∈ S, (c : ℤ) * i ∈ U) (i : Fin n) (r : Fin k) (t : Fin ℓ) :
    asReal (scale g c hc hm i) r t = (c : ℝ) * asReal (g i) r t := by
  change ((↑((c : ℤ) * (g i r t : ℤ))) : ℝ) = (c : ℝ) * (↑(g i r t : ℤ) : ℝ)
  push_cast
  rfl

private def unitBasis (A : Fin h → Mat k k) (D : ℕ) := fun i => (D : ℝ)⁻¹ • A i

private theorem unit_pivots (hp : Pivots A D) (hD : 0 < D) :
    Pivots (unitBasis A D) 1 := by
  intro i
  obtain ⟨r, s, hrs⟩ := hp i
  refine ⟨r,s, fun j => ?_⟩
  simp [unitBasis, hrs, hD.ne']

private theorem scaled_phase (hD : 0 < D) (g : Fin n ↪ Box S k ℓ)
    (hx : ∀ i ∈ S, (↑(1 : ℕ) : ℤ) * i ∈ U) (hy : ∀ i ∈ S, (D : ℤ) * i ∈ U)
    (θ : Fin h → ℝ) (i j : Fin n) :
    pairing (pencil (unitBasis A D) θ)
      (asReal (scale g 1 one_pos hx i)) (asReal (scale g D hD hy j)) =
    pairing (pencil A θ) (asReal (g i)) (asReal (g j)) := by
  rw [pencil_pairing, pencil_pairing]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  rw [pairing_eq, pairing_eq]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, asReal_scale, Nat.cast_one,
    one_mul, unitBasis, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hd : (D : ℝ) ≠ 0 := by positivity
  field_simp

/-- The height of the original θ, without multiplying the center or
the displacement by D. Only the constant depends on D. -/
theorem empirical_height [NeZero h] (hp : Pivots A D) (hD : 0 < D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) (hB : 0 ≤ B)
    (hsize : (N : ℝ) ^ (k*ℓ) / n ≤ B)
    (θ : Fin h → ℝ) (r : Fin h → ℚ) (t : Fin h → ℝ)
    (he : ∀ i, θ i = Arc.point N (r i) (t i))
    (harc : ∀ i, Arc.point N (r i) (t i) ∈ Arc.arc N (r i)) :
    maxHeight r t ^ ℓ * ‖empirical grid s (pencil A θ)‖ ^ 2 ≤ bound k ℓ ((D : ℝ)*R) B := by
  have hx : ∀ i ∈ S, (↑(1 : ℕ) : ℤ) * i ∈ larger S D :=
    fun i hi => Finset.mem_union_left _ (by simpa using hi)
  have hy : ∀ i ∈ S, (D : ℤ) * i ∈ larger S D :=
    fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  let a := scale grid 1 one_pos hx
  let b := scale grid D hD hy
  have hz := max_height (unit_pivots hp hD) hN
    (mul_nonneg (Nat.cast_nonneg D) hR) (larger_bound hD hR hbox)
    (weights a s N) (weights b s N) (weights_bound _ _ hB hsize) (weights_bound _ _ hB hsize)
    θ r t (fun i => by simpa using he i) harc
  rw [boxSum_weights a b s hN] at hz
  simpa only [a, b, scaled_phase hD grid hx hy, empirical] using hz

/-- The selected real part meets the same squared bound with the product mask. -/
theorem mask_height [NeZero h] (hp : Pivots A D) (hD : 0 < D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) (hB : 0 ≤ B)
    (hsize : (N : ℝ) ^ (k*ℓ) / n ≤ B) (z : Spectrum h) :
    maxHeight (fun i => (z.1 i).val) z.2 ^ ℓ *
      ‖mask N z * (empirical grid s (pencil A (points N z))).re‖ ^ 2 ≤
      bound k ℓ ((D : ℝ)*R) B := by
  by_cases hm : mask N z = 0
  · rw [hm, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact bound_nonneg (mul_nonneg (Nat.cast_nonneg D) hR) B
  obtain ⟨he, harc⟩ := mask_one hm
  rw [he, one_mul, Real.norm_eq_abs]
  have hn : 0 ≤ maxHeight (fun i => (z.1 i).val) z.2 :=
    le_trans (show 0 ≤ ((z.1 0).val.den : ℝ) * (1 + ‖z.2 0‖) by positivity)
      (Finset.le_sup' (fun i => ((z.1 i).val.den : ℝ) * (1 + ‖z.2 i‖)) (Finset.mem_univ _))
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (pow_nonneg hn ℓ))
    (empirical_height hp hD hN hR hbox grid s hB hsize (points N z) _ z.2 (fun _ => rfl) harc)

theorem empirical_continuous (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n))
    (A : Fin h → Mat k k) :
    Continuous (fun θ => empirical grid s (pencil A θ)) := by
  simp only [empirical, wave, pencil_pairing]
  fun_prop

theorem empirical_measurable (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n))
    (A : Fin h → Mat k k) (N : ℕ) :
    Measurable (fun z : Spectrum h => mask N z * (empirical grid s (pencil A (points N z))).re) :=
  (mask_measurable N).mul (Complex.continuous_re.measurable.comp
    ((empirical_continuous grid s A).measurable.comp (points_measurable N)))

/-- The only quantity in this majorant that needs to vary with the
congruence level is the reciprocal grid density bound B. -/
def minor (k ℓ D : ℕ) (R B : ℝ) (z : Spectrum h) :=
  firstBound (Real.sqrt (bound k ℓ ((D : ℝ) * R) B)) ((ℓ : ℝ) / 2 / h) z

theorem minor_integrable (hh : 0 < h) (hℓ : 4 * h < ℓ) :
    Integrable (minor k ℓ D R B) (spectral h) :=
  firstBound_half_integrable _ hℓ hh

/-- Uniform control of every masked empirical sum at the full range ℓ > 4h. -/
theorem empirical_le_minor (hh : 0 < h) (hℓ : 4 * h < ℓ)
    (hp : Pivots A D) (hD : 0 < D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) (hB : 0 ≤ B)
    (hsize : (N : ℝ) ^ (k*ℓ) / n ≤ B) (z : Spectrum h) :
    ‖mask N z * (empirical grid s (pencil A (points N z))).re‖ ≤ minor k ℓ D R B z := by
  let : NeZero h := ⟨hh.ne'⟩
  have ht (i : Fin h) : ((z.1 i).val.den : ℝ) * (1 + ‖z.2 i‖) ≤
      maxHeight (fun i => (z.1 i).val) z.2 :=
    Finset.le_sup' (fun i => ((z.1 i).val.den : ℝ) * (1 + ‖z.2 i‖)) (Finset.mem_univ i)
  have hq := (z.1 0).val.den_pos
  exact firstBound_of_sq hh hℓ z (lt_of_lt_of_le (by positivity) (ht 0)) ht
    (mask_height hp hD hN hR hbox grid s hB hsize z)

theorem empirical_integrable (hh : 0 < h) (hℓ : 4 * h < ℓ)
    (hp : Pivots A D) (hD : 0 < D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (grid : Fin n ↪ Box S k ℓ) (s : Finset (Fin n)) :
    Integrable (fun z => mask N z * (empirical grid s (pencil A (points N z))).re)
      (spectral h) := by
  exact (minor_integrable hh hℓ).mono'
    (empirical_measurable grid s A N).aestronglyMeasurable
    (Eventually.of_forall (empirical_le_minor hh hℓ hp hD hN hR hbox grid s
      (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (k * ℓ) / n) le_rfl))

end FiniteBorsuk.MatrixModel.Pivot
