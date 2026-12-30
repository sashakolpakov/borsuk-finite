import FiniteBorsuk.HeightArcReplace
import FiniteBorsuk.HeightArcKernel
import FiniteBorsuk.HeightArcCubes
import FiniteBorsuk.HeightArcTensor

/-!
Tail of the actual grid Fourier integrals, using the arithmetic
operator norm and two-ball Plancherel. The reciprocal square root
is applied to the reduced order to the seventh power.
-/

noncomputable section
namespace FiniteBorsuk.HeightArc
open Smooth Height RealTransfer.Arc MeasureTheory Set PointCount Configuration SieveData Prefix
open scoped Classical
attribute [local instance] Sieve.vectorEq

def oscillation (r : Center) (a b : Vector9) :=
  Sampling.wave (dot a b) (r.val:ℝ)

def averageGrid (S : Finset Vector9) (f g : Vector9 → Space → ℂ) (r : Center) (t : ℝ) :=
  paired S S (oscillation r) f g t / (S.card:ℂ)^2

variable {S : Finset Vector9} {f g : Vector9 → Space → ℂ}
  {s W : ℝ} {x y : Space} {T : ℕ}

theorem average_integrable (p : Position s x y)
    (hf : ∀ i, BallWeight x s (f i)) (hg : ∀ j, BallWeight y s (g j)) (S) (r) :
    Integrable (averageGrid S f g r) :=
  (integrable_finsetSum S (fun i _ => integrable_finsetSum S fun j _ =>
    (local_integrable p (hf i) (hg j)).const_mul (oscillation r i j))).div_const _

private theorem tail_constants {s W d : ℝ} (hs : 0 < s) (hw : 0 < W) (hd : 0 < d)
    {R T : ℝ} (hr : 0 < R) (ht : 0 < T) (h : T ≤ 4*R^2*s^2*W*d) :
    50*s^10 * W^((-7:ℝ)/2) / Real.sqrt (d^7) ≤
      6400*s^17*R^7/(T^3 * Real.sqrt T) := by
  have e : W^((-7:ℝ)/2) = (Real.sqrt (W^7))⁻¹ := by
    rw [neg_div,Real.rpow_neg hw.le,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hw.le]
    norm_num [div_eq_mul_inv]
  have h' : T^3 * Real.sqrt T ≤ 128*R^7*s^7*Real.sqrt (W^7)*Real.sqrt (d^7) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ht.le,mul_pow,Real.sq_sqrt (by positivity),
      mul_pow,Real.sq_sqrt (by positivity)]
    convert pow_le_pow_left₀ ht.le h 7 using 1 <;> ring
  rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  field_simp; ring

theorem total_sq
    (hf' : ∀ i ∈ S, lpNorm (f i) 2 volume ^ 2 ≤ 5*s^9) :
    (Smooth.total S f)^2 ≤ S.card * (5*s^9) := by
  rw [Smooth.total,Real.sq_sqrt (by positivity)]
  exact (Finset.sum_le_sum hf').trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

theorem paired_tail (p : Position s x y)
    (hf : ∀ i, BallWeight x s (f i)) (hg : ∀ j, BallWeight y s (g j))
    (hf' : ∀ i ∈ S, lpNorm (f i) 2 volume ^ 2 ≤ 5*s^9)
    (hg' : ∀ i ∈ S, lpNorm (g i) 2 volume ^ 2 ≤ 5*s^9)
    (r : Center) (hw : 0 < W) {d : ℝ} (hd : 0 < d)
    (hk : ∀ v : Vector9 → ℂ, d^7*(∑ i ∈ S, ‖∑ j ∈ S, v j * oscillation r i j‖^2) ≤
      (S.card:ℝ)^2 * ∑ j ∈ S, ‖v j‖^2) :
    (∫ t in {t : ℝ | W < |t|}, ‖averageGrid S f g r t‖) ≤
      50*s^10*W^((-7:ℝ)/2)/Real.sqrt (d^7) := by
  have hs := p.pos
  by_cases hc : (S.card:ℝ) = 0
  · have hS : S = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hc)
    subst S
    simp only [averageGrid,paired,Finset.sum_empty,zero_div,norm_zero,integral_zero]
    positivity
  have hpos := lt_of_le_of_ne (Nat.cast_nonneg S.card) (Ne.symm hc)
  let b := (S.card:ℝ) / Real.sqrt (d^7)
  have hb : 0 ≤ b := by unfold b; positivity
  have bound (v : Vector9 → ℂ) :
      (∑ i ∈ S, ‖∑ j ∈ S, oscillation r i j * v j‖^2) ≤ b^2 * ∑ j ∈ S, ‖v j‖^2 := by
    unfold b
    rw [div_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
      le_div_iff₀' (by positivity)]
    simpa only [mul_comm (v _)] using hk v
  let D := {t : ℝ | W < |t|}
  have hm : MeasurableSet D := measurableSet_lt measurable_const
    (show Measurable (fun t : ℝ => |t|) by fun_prop)
  have hw' : Measurable (D.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hm
  have hn (t : ℝ) : 0 ≤ D.indicator (fun _ => (1:ℝ)) t :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have B := (paired_weighted S S (oscillation r) hf hg hb bound p.pos p.xlo p.ylo p.perp
    hw' hn (by positivity) (tail_ok _ hw)).2
  let P := paired S S (oscillation r) f g
  have eq (t : ℝ) : D.indicator (fun _ => (1:ℝ)) t * ‖P t‖ =
      D.indicator (fun z => ‖P z‖) t := by
    by_cases h : t ∈ D <;> simp [h]
  unfold P at eq
  simp only [eq] at B
  rw [integral_indicator hm] at B
  have ht : Smooth.total S f * Smooth.total S g ≤ S.card*(5*s^9) := by
    nlinarith only [total_sq hf',total_sq hg',
      sq_nonneg (Smooth.total S f - Smooth.total S g)]
  simp only [averageGrid,norm_div,norm_pow,Complex.norm_natCast,integral_div]
  refine (div_le_div_of_nonneg_right B (by positivity)).trans ?_
  rw [mul_assoc _ (Smooth.total S f)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by unfold radius; positivity))
    (by positivity)).trans ?_
  unfold b radius
  have hpow : 0 < W^((-7:ℝ)/2) := by positivity
  field_simp; norm_num

theorem actual_tail {L i : ℕ} (p : Position s x y)
    (hf : ∀ a, BallWeight x s (f a)) (hg : ∀ a, BallWeight y s (g a))
    (hi : i < 16) (o : Param) (a : Vector9)
    (hf' : ∀ u ∈ permitted L (J^i) o a, lpNorm (f u) 2 volume ^ 2 ≤ 5*s^9)
    (hg' : ∀ u ∈ permitted L (J^i) o a, lpNorm (g u) 2 volume ^ 2 ≤ 5*s^9)
    (hL : 0 < L) (hM : M ∣ L) (r : Center) (hq : r.val.den ∣ L) (hT : 0 < T) :
    (∫ t in {t : ℝ | width T s r.val.den < |t|},
      ‖averageGrid (permitted L (J^i) o a) f g r t‖) ≤
      6400*s^17*((J:ℝ)^i)^7/((T:ℝ)^3 * Real.sqrt T) := by
  have hs := p.pos
  have hr : 0 < (J:ℝ) := Nat.cast_pos.mpr Paper.J_pos
  have hq' : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
  have hd : 0 < (reduced r (J^i):ℝ) := Nat.cast_pos.mpr (reduced_pos _ _)
  have hw : 0 < width T s r.val.den := by unfold width; positivity
  refine (paired_tail p hf hg hf' hg' r hw hd (arithmetic_l2 r hL hM hq hi o a)).trans ?_
  refine tail_constants hs hw hd (by positivity) (Nat.cast_pos.mpr hT) ?_
  have eq : r.val.den ∣ 4*(J^i)^2 * reduced r (J^i) := by
    have e := (reduced_dvd r (J^i) (reduced r (J^i))).mp (dvd_refl _)
    exact_mod_cast e
  have hq'' : (r.val.den:ℝ) ≤ 4*((J:ℝ)^i)^2 * (reduced r (J^i):ℝ) := by
    have h : 0 < 4*(J^i)^2 * reduced r (J^i) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (pow_pos Paper.J_pos _) _))
        (reduced_pos _ _)
    exact_mod_cast Nat.le_of_dvd h eq
  unfold width
  field_simp; nlinarith

end FiniteBorsuk.HeightArc
