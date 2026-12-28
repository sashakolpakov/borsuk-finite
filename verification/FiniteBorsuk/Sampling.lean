module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scalar Fourier sampling from interval occupancy

A sample is a finite indexed family. The indexing keeps multiplicities
when several frequencies have the same residue in the unit circle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace ComplexConjugate

namespace FiniteBorsuk.Sampling

variable {a b x M : ℝ}

/-- A value on an interval lies at most its total variation above the average. -/
theorem point_le_average {f g : ℝ → ℝ} (hg : Continuous g)
    (hder : ∀ t, HasDerivAt f (g t) t)
    (hM : 0 < M) (hwidth : M * (b - a) = 1) (hx : x ∈ Set.Icc a b) :
    f x ≤ M * (∫ t in a..b, f t) + ∫ t in a..b, |g t| := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  let V := ∫ t in a..b, |g t|
  have variation (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      |f v - f u| ≤ V := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder t) (hg.intervalIntegrable u v)
    rw [← h]
    exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_interval hu huv hv
        (Filter.Eventually.of_forall fun t => abs_nonneg (g t)) (hg.abs.intervalIntegrable _ _))
  have lower (y : ℝ) (hy : y ∈ Set.Icc a b) : f x - V ≤ f y := by
    rcases le_total x y with h | h
    · linarith [(abs_le.mp (variation x y hx.1 h hy.2)).1]
    · linarith [(abs_le.mp (variation y x hy.1 h hx.2)).2]
  have hint := intervalIntegral.integral_mono_on (hx.1.trans hx.2)
    (intervalIntegrable_const (c := f x - V)) (hf.intervalIntegrable (μ := volume) a b) lower
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have h := mul_le_mul_of_nonneg_left hint hM.le
  rw [← mul_assoc, hwidth, one_mul] at h
  exact sub_le_iff_le_add.mp h

/-- Young's inequality for the derivative of the squared norm. -/
private theorem inner_bound (hm : 0 < M) (u v : ℂ) :
    |2 * ⟪u, v⟫| ≤ M * ‖u‖ ^ 2 + M⁻¹ * ‖v‖ ^ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add, ← mul_assoc M M⁻¹, mul_inv_cancel₀ hm.ne']
  nlinarith only [sq_nonneg (M * ‖u‖ - ‖v‖)]

/-- Each sampled squared norm is bounded by an integral on its own cell. -/
theorem interval_l2 {P Q : ℝ → ℂ} (hQ : Continuous Q)
    (hder : ∀ t, HasDerivAt P (Q t) t)
    (hM : 0 < M) (hwidth : M * (b - a) = 1) (hx : x ∈ Set.Icc a b) :
    ‖P x‖ ^ 2 ≤ ∫ t in a..b, 2 * M * ‖P t‖ ^ 2 + M⁻¹ * ‖Q t‖ ^ 2 := by
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hG : Continuous (fun t => 2 * ⟪P t, Q t⟫) := continuous_const.mul (hP.inner hQ)
  have h := point_le_average hG (fun t => (hder t).norm_sq) hM hwidth hx
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (f := fun t => M * ‖P t‖ ^ 2) (g := fun t => |2 * ⟪P t, Q t⟫|)
    ((continuous_const.mul (hP.norm.pow 2)).intervalIntegrable _ _)
    (hG.abs.intervalIntegrable _ _)] at h
  refine h.trans (intervalIntegral.integral_mono_on (hx.1.trans hx.2) ?_ ?_ ?_)
  · exact ((continuous_const.mul (hP.norm.pow 2)).add hG.abs).intervalIntegrable _ _
  · exact ((continuous_const.mul (hP.norm.pow 2)).add
      (continuous_const.mul (hQ.norm.pow 2))).intervalIntegrable _ _
  · intro t _
    linarith only [inner_bound hM (P t) (Q t)]

variable {ι : Type*} {N L : ℕ}

/-- Samples assigned to N equal intervals, each receiving at most L indices.
A common endpoint may be assigned to either neighboring cell. -/
structure Occupancy (S : Finset ι) (p : ι → ℝ) (N L : ℕ) where
  tag : ι → ℕ
  lt : ∀ i ∈ S, tag i < N
  loc : ∀ i ∈ S, p i ∈ Set.Icc ((tag i : ℝ) / N) (((tag i : ℝ) + 1) / N)
  count : ∀ j < N, (S.filter fun i => tag i = j).card ≤ L

theorem Occupancy.sampling {S : Finset ι} {p : ι → ℝ} (O : Occupancy S p N L)
    (hN : 0 < N) {P Q : ℝ → ℂ} (hQ : Continuous Q) (hder : ∀ t, HasDerivAt P (Q t) t) :
    ∑ i ∈ S, ‖P (p i)‖ ^ 2 ≤
      (L : ℝ) * (2 * N * (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) +
        (N : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, ‖Q t‖ ^ 2) := by
  let A (j : ℕ) := (j : ℝ) / N
  let F (t : ℝ) := 2 * N * ‖P t‖ ^ 2 + (N : ℝ)⁻¹ * ‖Q t‖ ^ 2
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hF : Continuous F := (continuous_const.mul (hP.norm.pow 2)).add
      (continuous_const.mul (hQ.norm.pow 2))
  have width (j : ℕ) : (N : ℝ) * (A (j + 1) - A j) = 1 := by
    unfold A
    push_cast
    field_simp
    ring
  have hloc (i : ι) (hi : i ∈ S) : p i ∈ Set.Icc (A (O.tag i)) (A (O.tag i + 1)) := by
    simpa only [A, Nat.cast_add, Nat.cast_one] using O.loc i hi
  have hoff : ∀ i ∈ S, O.tag i ∈ Finset.range N :=
    fun i hi => Finset.mem_range.mpr (O.lt i hi)
  calc
    _ = ∑ j ∈ Finset.range N, ∑ i ∈ S with O.tag i = j, ‖P (p i)‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to hoff (fun i => ‖P (p i)‖ ^ 2)).symm
    _ ≤ ∑ j ∈ Finset.range N, (L : ℝ) * ∫ t in A j..A (j + 1), F t := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hle : A j ≤ A (j + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn.le
      have hnon : 0 ≤ ∫ t in A j..A (j + 1), F t :=
        intervalIntegral.integral_nonneg_of_forall hle fun t => by unfold F; positivity
      calc
        _ ≤ ∑ _i ∈ S with O.tag _i = j, ∫ t in A j..A (j + 1), F t := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hi
          exact interval_l2 hQ hder hn (width _) (hloc i hs)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast O.count j (Finset.mem_range.mp hj)) hnon
    _ = _ := by
      rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
        (a := A) (f := F) (fun j _ => hF.intervalIntegrable _ _),
        show A 0 = 0 by simp [A], show A N = 1 by exact div_self hn.ne']
      unfold F
      rw [intervalIntegral.integral_add
        (f := fun t => 2 * (N : ℝ) * ‖P t‖ ^ 2) (g := fun t => (N : ℝ)⁻¹ * ‖Q t‖ ^ 2)
        ((continuous_const.mul (hP.norm.pow 2)).intervalIntegrable _ _)
        ((continuous_const.mul (hQ.norm.pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]


/-- Unit-period exponential at an integer frequency. -/
def wave (n : ℤ) (x : ℝ) := fourier n (x : UnitAddCircle)

theorem wave_continuous (n : ℤ) : Continuous (wave n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fourier 1 n x).continuousAt

private theorem orthogonal (n m : ℤ) :
    (∫ x in (0 : ℝ)..1, conj (wave n x) * wave m x) = if n = m then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) m) n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [wave, one_div, inv_one, one_smul, zero_add, fourier_neg, smul_eq_mul,
    Pi.single_apply] using h

def poly (s : Finset ℤ) (u : ℤ → ℂ) (x : ℝ) := ∑ n ∈ s, u n * wave n x

theorem poly_continuous (s : Finset ℤ) (u : ℤ → ℂ) : Continuous (poly s u) :=
  continuous_finsetSum s fun n _ => continuous_const.mul (wave_continuous n)

private theorem norm_expand (s : Finset ℤ) (u : ℤ → ℂ) (x : ℝ) :
    (↑(‖poly s u x‖ ^ 2) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, (conj (u n) * u m) * (conj (wave n x) * wave m x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm]
  simp only [poly, map_sum, map_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Parseval on a finite frequency set, using Mathlib's orthogonality on
the unit circle with normalized Haar measure. -/
theorem parseval (s : Finset ℤ) (u : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖poly s u x‖ ^ 2) = ∑ n ∈ s, ‖u n‖ ^ 2 := by
  have hc (n m : ℤ) : Continuous (fun x => (conj (u n) * u m) * (conj (wave n x) * wave m x)) :=
    continuous_const.mul ((wave_continuous n).star.mul (wave_continuous m))
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [norm_expand]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_finsetSum (fun m _ => (hc n m).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, orthogonal]
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp [Complex.sq_norm, ← Complex.mul_conj, mul_comm]
    · intro m _ hm
      rw [ite_eq_right (Ne.symm hm), mul_zero]
  · exact fun n _ => (continuous_finsetSum s fun m _ => hc n m).intervalIntegrable _ _

def derivCoeff (u : ℤ → ℂ) (n : ℤ) := u n * (2 * (π : ℂ) * Complex.I * n)

theorem poly_deriv (s : Finset ℤ) (u : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (poly s u) (poly s (derivCoeff u) x) x := by
  unfold poly
  refine HasDerivAt.fun_sum fun n _ => ?_
  simpa only [wave, derivCoeff, Complex.ofReal_one, div_one, mul_assoc] using
    (hasDerivAt_fourier 1 n x).const_mul (u n)

/-- Bernstein's L² inequality for a finite trigonometric polynomial. -/
theorem deriv_l2 (s : Finset ℤ) (u : ℤ → ℂ) {D : ℝ}
    (hD : ∀ n ∈ s, |(n : ℝ)| ≤ D) :
    (∫ x in (0 : ℝ)..1, ‖poly s (derivCoeff u) x‖ ^ 2) ≤
      (2 * π * D) ^ 2 * ∑ n ∈ s, ‖u n‖ ^ 2 := by
  rw [parseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [derivCoeff, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_ofNat, mul_one, mul_comm ‖u n‖, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hD n hn) (by positivity)) _)
    (sq_nonneg _)

/-- The squared sampling constant for frequencies of size at most R·N. -/
theorem Occupancy.poly_sample {R : ℝ} {S : Finset ι} {p : ι → ℝ} (O : Occupancy S p N L)
    (hN : 0 < N) (s : Finset ℤ) (u : ℤ → ℂ) (hs : ∀ n ∈ s, |(n : ℝ)| ≤ R * N) :
    ∑ i ∈ S, ‖poly s u (p i)‖ ^ 2 ≤
      (L : ℝ) * N * (2 + (2 * π * R) ^ 2) * ∑ n ∈ s, ‖u n‖ ^ 2 := by
  have h := O.sampling hN (poly_continuous _ _) (poly_deriv s u)
  rw [parseval s u] at h
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (deriv_l2 s u hs) (by positivity))
      (2 * (N : ℝ) * ∑ n ∈ s, ‖u n‖ ^ 2)) (Nat.cast_nonneg L))
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_of_eq
  field_simp

section Rational

/-- A packing estimate with arbitrary increasing real coordinates. -/
private theorem packing (S : Finset ℤ) (v : ℤ → ℝ) {d W : ℝ} (hd : 0 < d)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → d ≤ v j - v i)
    (diam : ∀ i ∈ S, ∀ j ∈ S, v j - v i ≤ W) :
    S.card ≤ ⌊W / d⌋₊ + 1 := by
  by_cases hs : S.Nonempty
  · let a := S.min' hs
    let r (i : ℤ) := (v i - v a) / d
    have ham : a ∈ S := S.min'_mem hs
    have hr (i : ℤ) (hi : i ∈ S) : 0 ≤ r i := by
      apply div_nonneg _ hd.le
      rcases (show a ≤ i from S.min'_le _ hi).eq_or_lt with h | h
      · simp [h]
      · exact hd.le.trans (sep a ham i hi h)
    have hinc (i j : ℤ) (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) :
        ⌊r i⌋₊ < ⌊r j⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_succ]
      apply le_trans (add_le_add_left (Nat.floor_le (hr i hi)) 1)
      unfold r
      field_simp
      linarith [sep i hi j hj hlt]
    have hpack : S.card ≤ (Finset.range (⌊W / d⌋₊ + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun i => ⌊r i⌋₊)
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.floor_mono (div_le_div_of_nonneg_right (diam a ham i hi) hd.le)))
      · intro i hi j hj he
        rcases lt_trichotomy i j with h | h | h
        · exact False.elim ((hinc i j hi hj h).ne he)
        · exact h
        · exact False.elim ((hinc j i hj hi h).ne he.symm)
    exact hpack.trans_eq (Finset.card_range _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

variable {R : ℝ} {q : ℕ} {z : ℤ} {θ β : ℝ}

def height (N q : ℕ) (β : ℝ) : ℝ := q * (1 + (N : ℝ)^2 * |β|)

def key (q : ℕ) (z : ℤ) (θ : ℝ) (j : ℤ) : ℤ := z * j - q * ⌊j * θ⌋

private theorem key_eq (hq : 0 < q) (hθ : θ = (z : ℝ) / q + β) (j : ℤ) :
    (key q z θ j : ℝ) = q * (Int.fract (j * θ) - j * β) := by
  have hn : (0 : ℝ) < q := by exact_mod_cast hq
  unfold key Int.fract
  push_cast
  rw [hθ]
  field_simp
  ring

/-- Small total drift bounds the number of values of the integer key.
At a fixed key two indices differ by a multiple of q, and the fractional
parts differ by exactly β times the index difference. -/
theorem cell_count {S : Finset ℤ} (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (hcell : ∀ i ∈ S, ∀ j ∈ S, |Int.fract (j * θ) - Int.fract (i * θ)| * N ≤ 1) :
    S.card ≤ (⌊2 * R + 1⌋₊ + 1) * (⌊(2 * R + 1) * N / height N q β⌋₊ + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN' : (0 : ℝ) < N := by exact_mod_cast hq.trans_le hqN
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  let p (i : ℤ) := Int.fract (i * θ)
  let A := key q z θ
  have delta (i j : ℤ) :
      (A j : ℝ) - A i = q * ((p j - p i) - ((j : ℝ) - i) * β) := by
    unfold A p
    rw [key_eq hq hθ j, key_eq hq hθ i]
    ring
  have width (i : ℤ) (hi : i ∈ S) (j : ℤ) (hj : j ∈ S) :
      |(j : ℝ) - i| ≤ 2 * R * N := by
    linarith [abs_sub (j : ℝ) i, hbox i hi, hbox j hj]
  have few : (S.image A).card ≤ ⌊2 * R + 1⌋₊ + 1 := by
    have h := packing (S.image A) (fun n => (n : ℝ)) (W := 2 * R + 1) (d := 1) (by norm_num)
    have count : (S.image A).card ≤ ⌊(2 * R + 1) / 1⌋₊ + 1 := by
      apply h
      · intro i _ j _ hlt
        exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
      · intro y hy x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have h1 : |p j - p i| * q ≤ 1 :=
          (mul_le_mul_of_nonneg_left hqN' (abs_nonneg _)).trans (hcell i hi j hj)
        have h2 : |(j : ℝ) - i| * |β| * q ≤ 2 * R := by
          have hmul := mul_le_mul_of_nonneg_right (width i hi j hj)
            (mul_nonneg (abs_nonneg β) hq'.le)
          linarith only [hmul, mul_le_mul_of_nonneg_left hβ hR]
        rw [delta]
        apply le_trans (le_abs_self _)
        rw [abs_mul, abs_of_pos hq']
        apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) hq'.le)
        rw [abs_mul]
        linarith only [h1, h2]
    rw [div_one] at count
    exact count
  let B : ℝ := 1 + (N : ℝ)^2 * |β|
  have hB : 0 < B := by unfold B; positivity
  have class_count (y : ℤ) :
      (S.filter fun i => A i = y).card ≤ ⌊(2 * R + 1) * N / height N q β⌋₊ + 1 := by
    apply packing _ (fun i => (i : ℝ) * B) (show 0 < height N q β from mul_pos hq' hB)
    · intro i hi j hj hij
      have he := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm
      have hd : (q : ℤ) ∣ j - i := by
        apply hcop.dvd_of_dvd_mul_left
        refine ⟨⌊j * θ⌋ - ⌊i * θ⌋, ?_⟩
        unfold A key at he
        rw [mul_sub, mul_sub]
        linarith only [he]
      have hqle : (q : ℝ) ≤ j - (i : ℝ) := by
        exact_mod_cast Int.le_of_dvd (sub_pos.mpr hij) hd
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right hqle hB.le
    · intro i hi j hj
      obtain ⟨hi', hiA⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj', hjA⟩ := Finset.mem_filter.mp hj
      have h := delta i j
      rw [hiA, hjA, sub_self, eq_comm] at h
      have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hq'.ne')
      have hc : |p j - p i| * N ≤ 1 := hcell i hi' j hj'
      rw [he, abs_mul] at hc
      rw [← sub_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hB.le)
      unfold B
      linarith only [width i hi' j hj', mul_le_mul_of_nonneg_right hc hN'.le]
  have hm : Set.MapsTo A (↑S) (↑(S.image A)) := fun _ hi => Finset.mem_image_of_mem _ hi
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply le_trans (Finset.sum_le_sum (fun y _ => class_count y))
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ few

/-- Tag a sample by the bin containing its fractional part. -/
def rational_occupancy {S : Finset ℤ} (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N) :
    Occupancy S (fun j => Int.fract (j * θ)) N ((⌊2 * R + 1⌋₊ + 1) * (⌊(2 * R + 1) * N / height N q β⌋₊ + 1)) := by
  let p (i : ℤ) := Int.fract (i * θ)
  let tag (i : ℤ) := ⌊p i * N⌋₊
  have hn : (0 : ℝ) < N := by exact_mod_cast hq.trans_le hqN
  have hp (i : ℤ) : 0 ≤ p i * N := mul_nonneg (Int.fract_nonneg _) hn.le
  have lb (i : ℤ) : (tag i : ℝ) ≤ p i * N := Nat.floor_le (hp i)
  have ub (i : ℤ) : p i * N < (tag i : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨tag, fun i _ => (Nat.floor_lt (hp i)).mpr
      (mul_lt_of_lt_one_left hn (Int.fract_lt_one _)),
    fun i _ => ⟨(div_le_iff₀ hn).mpr (lb i), (le_div_iff₀ hn).mpr (ub i).le⟩, ?_⟩
  intro k _
  apply cell_count hR hq hqN hcop hθ hβ (fun i hi => hbox i (Finset.mem_filter.mp hi).1)
  intro i hi j hj
  have he : tag i = tag j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  change |p j - p i| * N ≤ 1
  have hmul : |(p j - p i) * N| = |p j - p i| * N := by rw [abs_mul, abs_of_pos hn]
  rw [← hmul, sub_mul, abs_sub_le_iff]
  have he' : (tag i : ℝ) = tag j := congrArg Nat.cast he
  constructor <;> linarith only [lb i, lb j, ub i, ub j, he']

/-- The squared one-dimensional operator norm estimate, including β = 0.
Both the sampling indices and the frequencies may be arbitrary subsets of the box. -/
theorem minor_arc {S : Finset ℤ} (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (s : Finset ℤ) (u : ℤ → ℂ) (hs : ∀ n ∈ s, |(n : ℝ)| ≤ R * N) :
    height N q β * (∑ j ∈ S, ‖poly s u (j * θ)‖ ^ 2) ≤
      ((⌊2 * R + 1⌋₊ : ℝ) + 1) * (2 * R + 3) * (N : ℝ)^2 * (2 + (2 * π * R)^2) * ∑ n ∈ s, ‖u n‖ ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hq.trans_le hqN
  have hqn : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hh : 0 < height N q β := by unfold height; positivity
  have hheight : height N q β ≤ 2 * N := by
    unfold height
    linarith only [hqn, mul_le_mul_of_nonneg_left hβ hn.le]
  let L := (⌊2 * R + 1⌋₊ + 1) * (⌊(2 * R + 1) * N / height N q β⌋₊ + 1)
  have hf : (⌊(2 * R + 1) * N / height N q β⌋₊ : ℝ) * height N q β ≤ (2 * R + 1) * N :=
    (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  let C := ((⌊2 * R + 1⌋₊ : ℝ) + 1) * (2 * R + 3)
  have hL : (L : ℝ) * height N q β ≤ C * N := by
    unfold L
    push_cast
    unfold C
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hf, hheight]
  have h := (rational_occupancy hR hq hqN hcop hθ hβ hbox).poly_sample (hq.trans_le hqN) s u hs
  have hp (j : ℤ) : poly s u (Int.fract (j * θ)) = poly s u (j * θ) := by
    simp only [poly, wave, AddCircle.coe_fract]
  simp_rw [hp] at h
  apply le_trans (mul_le_mul_of_nonneg_left h hh.le)
  calc
    _ = ((L : ℝ) * height N q β) * (N * (2 + (2 * π * R)^2) * ∑ n ∈ s, ‖u n‖ ^ 2) := by
      unfold L
      ring
    _ ≤ (C * N) * (N * (2 + (2 * π * R)^2) * ∑ n ∈ s, ‖u n‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by unfold C; ring

end Rational

section Tensor

variable {α : Type*} [Fintype α]

private theorem sum_cons {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : (Fin (n + 1) → α) → A) :
    ∑ x, f x = ∑ a, ∑ b, f (Fin.cons a b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- The squared operator norm bound tensorizes over boxes. -/
theorem tensor {H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (K : α → α → ℂ)
    (h : ∀ u : α → ℂ, H * (∑ x, ‖∑ y, u y * K x y‖ ^ 2) ≤ C * ∑ y, ‖u y‖ ^ 2)
    (n : ℕ) (u : (Fin n → α) → ℂ) :
    H ^ n * (∑ x : Fin n → α, ‖∑ y, u y * ∏ i, K (x i) (y i)‖ ^ 2) ≤
      C ^ n * ∑ y, ‖u y‖ ^ 2 := by
  induction n with
  | zero =>
    let a : Fin 0 → α := Fin.elim0
    simp only [Fintype.sum_subsingleton _ a, Finset.univ_eq_empty, Finset.prod_empty,
      pow_zero, one_mul, mul_one, le_refl]
  | succ n ih =>
    let v (a : α) (y : Fin n → α) := ∑ b, u (Fin.cons b y) * K a b
    have eq (a : α) (x : Fin n → α) :
        (∑ y, u y * ∏ i, K ((Fin.cons a x : Fin (n + 1) → α) i) (y i)) =
          ∑ y, v a y * ∏ i, K (x i) (y i) := by
      rw [sum_cons, Finset.sum_comm]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, v, Finset.sum_mul, mul_assoc]
    rw [sum_cons, sum_cons (fun y => ‖u y‖ ^ 2)]
    simp_rw [eq]
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => ih (v a))
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := Finset.sum_le_sum (s := Finset.univ)
      (fun y _ => h (fun b => u (Fin.cons b y)))
    change (∑ y, H * ∑ a, ‖v a y‖ ^ 2) ≤ _ at h2
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_comm (f := fun y b => ‖u (Fin.cons b y)‖ ^ 2)] at h2
    rw [pow_succ', pow_succ, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left h1 hH)
    rw [mul_left_comm, mul_assoc (C ^ n)]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hC _)

end Tensor

/-- Explicit constant in the bound for a single coordinate. -/
def sampleConstant (R : ℝ) : ℝ :=
  ((⌊2 * R + 1⌋₊ : ℝ) + 1) * (2 * R + 3) * (2 + (2 * π * R)^2)

/-- The dot product phase on an integer box. -/
def phase {S : Finset ℤ} {n : ℕ} (θ : ℝ) (x y : Fin n → S) : ℂ :=
  Complex.exp (2 * (π : ℂ) * Complex.I * θ * ((∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) : ℂ))

theorem phase_product {S : Finset ℤ} {n : ℕ} (θ : ℝ) (x y : Fin n → S) :
    phase θ x y = ∏ i, wave (y i) ((x i : ℤ) * θ) := by
  unfold phase
  rw [Int.cast_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [wave, fourier_coe_apply]
  push_cast
  congr 1
  ring

/-- The n-dimensional squared norm estimate on a box, with no normalization. -/
theorem minor_arc_box {S : Finset ℤ} {R θ β : ℝ} {q : ℕ} {z : ℤ}
    (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (n : ℕ) (u : (Fin n → S) → ℂ) :
    height N q β ^ n * (∑ x, ‖∑ y, u y * phase θ x y‖ ^ 2) ≤
      (sampleConstant R * N ^ 2) ^ n * ∑ y, ‖u y‖ ^ 2 := by
  let K (a b : S) := wave (b : ℤ) ((a : ℤ) * θ)
  have scalar (v : S → ℂ) :
      height N q β * (∑ x, ‖∑ y, v y * K x y‖ ^ 2) ≤
        sampleConstant R * N ^ 2 * ∑ y, ‖v y‖ ^ 2 := by
    let w (i : ℤ) := if hi : i ∈ S then v ⟨i, hi⟩ else 0
    have h := minor_arc hR hq hqN hcop hθ hβ hbox S w hbox
    unfold poly at h
    simp_rw [← Finset.sum_coe_sort S] at h
    have he : sampleConstant R * N ^ 2 =
        ((⌊2 * R + 1⌋₊ : ℝ) + 1) * (2 * R + 3) * (N : ℝ)^2 * (2 + (2 * π * R)^2) := by
      unfold sampleConstant
      ring
    rw [he]
    simpa only [w, dite_eq_left (Subtype.property _), K] using h
  simp_rw [phase_product]
  exact tensor (by unfold height; positivity) (by unfold sampleConstant; positivity) K scalar n u

/-- Bilinear minor-arc estimate. Taking both coefficient families to be the
indicator of a subset of the box yields the squared exponential sum bound. -/
theorem minor_arc_bilinear {S : Finset ℤ} {R θ β : ℝ} {q : ℕ} {z : ℤ}
    (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (n : ℕ) (v u : (Fin n → S) → ℂ) :
    height N q β ^ n * ‖∑ x, ∑ y, v x * u y * phase θ x y‖ ^ 2 ≤
      (sampleConstant R * N ^ 2) ^ n * (∑ x, ‖v x‖ ^ 2) * ∑ y, ‖u y‖ ^ 2 := by
  have hH : 0 ≤ height N q β := by unfold height; positivity
  let w (x : Fin n → S) := ∑ y, u y * phase θ x y
  have hsq : ‖∑ x, v x * w x‖ ^ 2 ≤ (∑ x, ‖v x‖ ^ 2) * ∑ x, ‖w x‖ ^ 2 := by
    apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v x‖)
      (fun x => ‖w x‖))
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun x => v x * w x)
  have he : (∑ x, ∑ y, v x * u y * phase θ x y) = ∑ x, v x * w x := by
    simp only [w, Finset.mul_sum, mul_assoc]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left hsq (pow_nonneg hH n))
  rw [mul_left_comm, mul_comm (_ ^ n) (∑ x, ‖v x‖ ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (minor_arc_box hR hq hqN hcop hθ hβ hbox n u) (by positivity)

theorem card_box {R : ℝ} {S : Finset ℤ} (hR : 0 ≤ R) (hN : 0 < N)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N) :
    (S.card : ℝ) ≤ (2 * R + 1) * N := by
  have h : S.card ≤ ⌊(2 * R * N : ℝ) / 1⌋₊ + 1 := by
    apply packing _ (fun i => (i : ℝ)) (by norm_num)
    · intro i _ j _ hlt
      exact_mod_cast (show (1 : ℤ) ≤ j - i by omega)
    · intro i hi j hj
      linarith only [(abs_le.mp (hbox i hi)).1, (abs_le.mp (hbox j hj)).2]
  rw [div_one] at h
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hc
  linarith only [hn, hc, Nat.floor_le (show 0 ≤ 2 * R * N by positivity)]

theorem l2_box {S : Finset ℤ} {R B : ℝ} {n : ℕ} (hR : 0 ≤ R) (hN : 0 < N)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (u : (Fin n → S) → ℂ) (hu : ∀ y, ‖u y‖ ≤ B) :
    (∑ y, ‖u y‖ ^ 2) ≤ ((2 * R + 1) * N)^n * B ^ 2 := by
  apply le_trans (Finset.sum_le_card_nsmul _ _ (B ^ 2)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hu x) _))
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_box hR hN hbox) n) (sq_nonneg _)

/-- Squared decay of the normalized bilinear sum with bounded coefficients.
No regularity, density or sign assumptions on the coefficient families are needed. -/
theorem minor_arc_normalized {S : Finset ℤ} {R θ β B : ℝ} {q : ℕ} {z : ℤ}
    (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (n : ℕ) (v u : (Fin n → S) → ℂ) (hv : ∀ x, ‖v x‖ ≤ B) (hu : ∀ y, ‖u y‖ ≤ B) :
    height N q β ^ n * ‖(∑ x, ∑ y, v x * u y * phase θ x y) / (N : ℂ) ^ (2 * n)‖ ^ 2 ≤
      (sampleConstant R * (2 * R + 1)^2) ^ n * B ^ 4 := by
  have hn := hq.trans_le hqN
  have hc : 0 ≤ sampleConstant R := by unfold sampleConstant; positivity
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (minor_arc_bilinear hR hq hqN hcop hθ hβ hbox n v u)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (l2_box hR hn hbox v hv) (by positivity))
    (l2_box hR hn hbox u hu) (by positivity) (by positivity))
  rw [pow_mul]
  simp only [mul_pow, ← pow_mul]
  apply le_of_eq
  ring

/-- Squared bound for a sum of terms with a common squared bound. -/
private theorem aggregate {α : Type*} [Fintype α] {H C : ℝ} (hH : 0 ≤ H)
    (f : α → ℂ) (h : ∀ x, H * ‖f x‖ ^ 2 ≤ C) :
    H * ‖∑ x, f x‖ ^ 2 ≤ (Fintype.card α : ℝ)^2 * C := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : α => (1 : ℝ)) (fun x => ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  apply le_trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans hs) hH)
  rw [mul_left_comm, Finset.mul_sum, sq (Fintype.card α : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun x => H * ‖f x‖ ^ 2) C (fun x _ => h x)

/-- Loss in the constant from an extra set of frozen variables. -/
theorem aggregate_box {S : Finset ℤ} {m : ℕ} {R H C : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hN : 0 < N) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (f : (Fin m → S) → ℂ) (h : ∀ x, H * ‖f x‖ ^ 2 ≤ C) :
    H * ‖(∑ x, f x) / (N : ℂ)^m‖ ^ 2 ≤ (2 * R + 1) ^ (2 * m) * C := by
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (aggregate hH f h)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (card_box hR hN hbox) m) 2) hC)
  apply le_of_eq
  rw [mul_pow]
  ring

/-- A sum with two blocks of frozen coordinates. For each fixed pair the
remaining phase is a dot product. Factors depending on just one active block
are allowed in the bounded coefficients, even if they depend on both frozen blocks. -/
theorem minor_arc_frozen {S : Finset ℤ} {R θ β B : ℝ} {q : ℕ} {z : ℤ}
    (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (hθ : θ = (z : ℝ) / q + β)
    (hβ : |β| * N * q ≤ 1) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (m n : ℕ) (v u : (Fin m → S) → (Fin m → S) → (Fin n → S) → ℂ)
    (hv : ∀ a b x, ‖v a b x‖ ≤ B) (hu : ∀ a b y, ‖u a b y‖ ≤ B) :
    height N q β ^ n *
      ‖(∑ a, ∑ b, ∑ x, ∑ y, v a b x * u a b y * phase θ x y) / (N : ℂ) ^ (2 * (m + n))‖ ^ 2 ≤
      (2 * R + 1) ^ (4 * m) * ((sampleConstant R * (2 * R + 1)^2) ^ n * B ^ 4) := by
  have hn := hq.trans_le hqN
  have hH : 0 ≤ height N q β ^ n := by unfold height; positivity
  have hC : 0 ≤ (sampleConstant R * (2 * R + 1)^2) ^ n * B ^ 4 := by
    unfold sampleConstant
    positivity
  let F (a b : Fin m → S) :=
    (∑ x, ∑ y, v a b x * u a b y * phase θ x y) / (N : ℂ) ^ (2 * n)
  have h := aggregate_box hH (mul_nonneg (pow_nonneg (by positivity) (2 * m)) hC)
    hR hn hbox (fun a => (∑ b, F a b) / (N : ℂ) ^ m)
    (fun a => aggregate_box hH hC hR hn hbox (F a)
      (fun b => minor_arc_normalized hR hq hqN hcop hθ hβ hbox n
        (v a b) (u a b) (hv a b) (hu a b)))
  unfold F at h
  simp only [← Finset.sum_div, div_div, ← pow_add] at h
  rw [show 2 * (m + n) = 2 * n + m + m by omega, show 4 * m = 2 * m + 2 * m by omega,
    pow_add (2 * R + 1), mul_assoc]
  exact h

end FiniteBorsuk.Sampling
