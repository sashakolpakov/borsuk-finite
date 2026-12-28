module

public import FiniteBorsuk.RealMinor

/-!
# From indexed sublists to a function on the whole box

The Fourier estimate is normalized by the side scale N, whereas
marked probabilities have mass one. We keep track of both factors.
-/

@[expose] public noncomputable section
open scoped Classical
namespace FiniteBorsuk.RealTransfer.Arc

variable {S : Finset ℤ} {n : ℕ} (grid : Fin n ↪ (Fin 9 → S))
    (s : Finset (Fin n)) (N : ℕ) (c : ℝ)

def boxWeights (x : Fin 9 → S) : ℂ :=
  if x ∈ s.map grid then ((c * N^9 / n : ℝ) : ℂ) else 0

theorem boxWeights_bound {B : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : c * N^9 / n ≤ B) (x : Fin 9 → S) :
    ‖boxWeights grid s N c x‖ ≤ B := by
  unfold boxWeights
  split
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact h
  · rwa [norm_zero]

theorem boxWeights_support
    (hs : ∀ i ∈ s, ∀ j ∈ s, (∑ k, (grid i k : ℤ) * (grid j k : ℤ) : ℤ) ≠ 0)
    (x y : Fin 9 → S) (hx : boxWeights grid s N c x ≠ 0) (hy : boxWeights grid s N c y ≠ 0) :
    (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0 := by
  have hm (z : Fin 9 → S) (hz : boxWeights grid s N c z ≠ 0) : z ∈ s.map grid := by
    by_contra hn
    exact hz (ite_eq_right hn)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hm x hx)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (hm y hy)
  exact hs i hi j hj

theorem boxWeights_sum (hN : 0 < N) (θ : ℝ) :
    (boxSum N (boxWeights grid s N c) θ).re =
      ((n : ℝ)⁻¹)^2 * ∑ i ∈ s, ∑ j ∈ s, c^2 * (Sampling.phase θ (grid i) (grid j)).re := by
  let E := s.map grid
  have hx (x : Fin 9 → S) (he : x ∉ E) : boxWeights grid s N c x = 0 := ite_eq_right he
  have h (x : Fin 9 → S) (he : x ∈ E) :
      boxWeights grid s N c x = ((c * N^9 / n : ℝ) : ℂ) := ite_eq_left he
  let F (x y : Fin 9 → S) := boxWeights grid s N c x * boxWeights grid s N c y *
    Sampling.phase θ x y
  have hs : (∑ x, ∑ y, F x y) = ∑ x ∈ E, ∑ y ∈ E, F x y := by
    symm
    trans ∑ x ∈ E, ∑ y, F x y
    · refine Finset.sum_congr rfl fun x _ =>
        Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp [F, hx y hy]
    · exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx' => by simp [F, hx x hx']
  change ((∑ x, ∑ y, F x y) / (N : ℂ) ^ (2*9)).re = _
  rw [hs]
  simp only [E, Finset.sum_map, Finset.sum_div, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  unfold F
  rw [h _ (Finset.mem_map_of_mem grid hi), h _ (Finset.mem_map_of_mem grid hj)]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.div_ofReal_re, Complex.re_ofReal_mul]
  field_simp
  ring

end FiniteBorsuk.RealTransfer.Arc
