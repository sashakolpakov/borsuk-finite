import FiniteBorsuk.RankCapTrace

/-!
# Successive moments when the first moment is isotropic

The polynomial identity from the dual deformations has incompatible
second traces in every odd degree above one. This forces all radial
moments to agree with the unrestricted moments times the mass.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.RankCap
open Series

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [FiniteDimensional ℝ K]
  [NormedStarGroup K] [MeasurableSpace K] [BorelSpace K] {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

local notation "E" => V K n
local notation "S" => U K n
local notation "σ" => angular K n
local notation "β₀" => params K n
local notation "q₀" => Beta.order β₀
local notation "onb" => stdOrthonormalBasis ℝ E
local notation "d₀" => (Module.finrank ℝ E : ℝ)
local notation "k₀" => (Beta.k β₀:ℝ)

def centered (A : Set S) (f : S → ℝ) := (∫ x in A, f x ∂σ) - (σ).real A * ∫ x, f x ∂σ

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [Fact (3 ≤ n)] in
theorem centered_sum (A : Set S) {ι : Type} [Fintype ι] (f : ι → S → ℝ)
    (h : ∀ i, Continuous (f i)) :
    ∑ i, centered A (f i) = centered A (fun x => ∑ i, f i x) := by
  have hi (i) : Integrable (f i) σ :=
    (h i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold centered
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, integral_finsetSum,integral_finsetSum]
  · exact fun i _ => hi i
  · exact fun i _ => (hi i).integrableOn

omit [StarRing K] [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [Fact (3 ≤ n)] in
theorem centered_comb (A : Set S) (u v : ℝ) {f g : S → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    centered A (fun x => u*f x + v*g x) = u*centered A f + v*centered A g := by
  have hi : Integrable (fun x => u*f x) σ :=
    (continuous_const.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => v*g x) σ :=
    (continuous_const.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold centered
  rw [integral_add hi.integrableOn hj.integrableOn,integral_add hi hj,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul]
  ring

omit [SMulCommClass ℝ K K] [IsScalarTower ℝ K K] [Scalars K] [NormedStarGroup K] [NeZero n] [Fact (3 ≤ n)] in
theorem centered_zed (A : Set S) (j : ℕ) (e : E) :
    centered A (fun x => zed e x ^ j) = P A j e := rfl

theorem traceZ (A : Set S) (j : ℕ) (e : E) :
    ∑ i, centered A (cZ j e (onb i)) =
      (-2*k₀*(j+2:ℝ))*P A (j+1) e + (2*(j+2:ℝ)*(j+1:ℝ)*‖e‖^2)*P A j e := by
  rw [centered_sum A (fun i => cZ j e (onb i)) (fun i => ((zed_jet e (onb i)).pow j).cc)]
  simp_rw [sum_cZ]
  exact centered_comb A _ _ (f:=fun x => zed e x ^ (j+1)) (g:=fun x => zed e x ^ j)
    ((zed_cont e).pow (j+1)) ((zed_cont e).pow j)

theorem traceN (A : Set S) (j : ℕ) (e : E) :
    ∑ i, centered A (cN j e (onb i)) =
      ‖e‖^2 * ∑ i, centered A (cZ j e (onb i)) + (d₀ + 4*(j+2:ℝ))*P A (j+2) e := by
  have hc (i) : Continuous (cZ j e (onb i)) := ((zed_jet e (onb i)).pow j).cc
  rw [centered_sum A (fun i => cN j e (onb i))
    (fun i => ((nrm_jet e (onb i)).mul ((zed_jet e (onb i)).pow j)).cc),
    centered_sum A _ hc]
  simp_rw [sum_cN]
  exact centered_comb A _ _ (f:=fun x => ∑ i, cZ j e (onb i) x)
    (g:=fun x => zed e x ^ (j+2))
    (continuous_finsetSum Finset.univ (fun i _ => hc i)) ((zed_cont e).pow (j+2))

theorem quadZ (A : Set S) (j : ℕ) (e v : E) :
    QuadLim (fun t => P A (j+2) (e+t • v)) (centered A (cZ j e v)) := by
  have h := (zed_jet e v).pow j
  exact (h.integral ((σ).restrict A)).sub ((h.integral σ).mul ((σ).real A))

theorem quadN (A : Set S) (j : ℕ) (e v : E) :
    QuadLim (fun t => ‖e+t • v‖^2 * P A (j+2) (e+t • v)) (centered A (cN j e v)) := by
  have h := (nrm_jet e v).mul ((zed_jet e v).pow j)
  have he (t : ℝ) : ‖e+t • v‖^2 * P A (j+2) (e+t • v) =
      centered A (fun x => ‖e+t • v‖^2 * zed (e+t • v) x ^ (j+2)) := by
    unfold P gap centered
    rw [integral_const_mul,integral_const_mul]; ring
  simp_rw [he]
  exact (h.integral ((σ).restrict A)).sub ((h.integral σ).mul ((σ).real A))

private theorem no_trace (p : Beta) (j : ℕ) {w : ℝ}
    (ht : coeff p.order (j+2+1) * (-2*(p.k:ℝ)*(↑(j+1)+2:ℝ)*w) =
      - (p.k:ℝ) * coeff p.order (j+2) * ((p.N + 4*(j+2:ℝ))*w)) : w = 0 := by
  have h := coeff_step p.order (j+2)
  push_cast at h ht
  rw [show (p.order:ℝ) = p.N/2-1 by linarith [p.order_eq]] at h
  have hn : 2*(p.k:ℝ)*(j+2:ℝ)*coeff p.order (j+2)*w = 0 := by
    linear_combination ht - 2*(p.k:ℝ)*w*h
  have hp := coeff_pos p.order (j+2)
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast p.k_pos
  exact (mul_eq_zero.mp hn).resolve_left (by positivity)

theorem kill_trace {A : Set S} (j : ℕ)
    (h₀ : ∀ i < j+2, ∀ e : E, P A i e = 0)
    (h : ∀ v : E, coeff q₀ (j+2+1) * P A (j+2+1) v =
      -k₀ * coeff q₀ (j+2) * (‖v‖^2 * P A (j+2) v)) (e : E) :
    P A (j+2) e = 0 := by
  have hv (v : E) : coeff q₀ (j+2+1) * centered A (cZ (j+1) e v) =
      -k₀ * coeff q₀ (j+2) * centered A (cN j e v) :=
    ((quadZ A (j+1) e v).mul _).unique ((quadN A j e v).mul _) (fun t => h _)
  have hs : (∑ i, coeff q₀ (j+2+1) * centered A (cZ (j+1) e (onb i))) =
      ∑ i, -k₀ * coeff q₀ (j+2) * centered A (cN j e (onb i)) :=
    Finset.sum_congr rfl (fun i _ => hv (onb i))
  rw [← Finset.mul_sum,← Finset.mul_sum,traceZ,traceN,traceZ] at hs
  simp only [h₀ (j+1) (by omega),h₀ j (by omega),mul_zero,zero_add,add_zero] at hs
  apply no_trace β₀ j
  rw [params_N]
  exact hs

theorem all_P {A : Set S} (hA : MeasurableSet A)
    (hi : ∀ x ∈ A, ∀ y ∈ A, H x.val y.val ≠ 0) (hα : (σ).real A = (β₀).B (1/2))
    (h₁ : ∀ e : E, P A 1 e = 0) (m : ℕ) (v : E) : P A m v = 0 := by
  have hsteps (r : ℕ) : ∀ i < 2*r+1, ∀ e : E, P A i e = 0 := by
    induction r with
    | zero =>
      intro i hi e
      have he : i = 0 := by omega
      simp [P,gap,he]
    | succ r hr =>
      have h := odd_law hA hi hα (show Odd (2*r+1) from ⟨r,rfl⟩) hr h₁
      have hodd (e : E) : P A (2*r+1) e = 0 := by
        cases r with
        | zero => exact h₁ e
        | succ r =>
          rw [show 2*(r+1)+1 = (2*r+1)+2 by omega] at h hr ⊢
          exact kill_trace _ hr h e
      intro i hle e
      rcases lt_trichotomy i (2*r+1) with h'|h'|h'
      · exact hr i h' e
      · rw [h']; exact hodd e
      · have he : i = 2*r+1+1 := by omega
        rw [he]
        have hw := h e
        rw [hodd,mul_zero,mul_zero] at hw
        exact (mul_eq_zero.mp hw).resolve_left (coeff_pos _ _).ne'
  exact hsteps m _ (by omega) v

end FiniteBorsuk.RankCap
