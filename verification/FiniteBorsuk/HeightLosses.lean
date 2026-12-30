import FiniteBorsuk.HeightClassify
import FiniteBorsuk.HeightArcSeries
import FiniteBorsuk.HeightCenteredComparison

/-!
Scalar budgets for the three groups of nonprincipal characters,
and the largest normalized mass on all the supplementary grids.
-/
noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height
open HeightArc
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

def largeCost (m : ℕ) := 2 / (3 * Real.sqrt ((m:ℝ)^3))
def jumpCost := (2*430) / Real.sqrt (10^55)
def oddCost (p : ℝ) := Real.sqrt (80*lambda*p) * (1 / (5 * Real.sqrt (2999^5)))

theorem large_sq {m : ℕ} (hm : 0 < m) :
    9*((m^3:ℕ):ℝ)*largeCost m^2 ≤ 4 := by
  rw [largeCost,Nat.cast_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp
  <;> ring

theorem jump_sq : 10^55 * jumpCost^2 ≤ (2*430:ℝ)^2 := by
  rw [jumpCost,div_pow,Real.sq_sqrt (by positivity)]
  norm_num

theorem odd_sq {p : ℝ} (hp : 0 ≤ p) :
    25 * 2999^5 * oddCost p ^ 2 ≤ 80 * lambda * p := by
  have hl := (by norm_num : (0:ℝ) ≤ 1/2).trans lambda_lower
  rw [oddCost,mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem remaining_tail {T R : ℕ} (hp : 0 < R) :
    (∑ d ∈ (leftover T (R^2*J) M).image (orderR R), 1 / Real.sqrt ((d:ℝ)^5)) ≤
      largeCost M + jumpCost := by
  let E := (leftover T (R^2*J) M).image (orderR R)
  have h : ∀ d ∈ E, ¬M < d → 0 < d ∧ ∃ p ∈ smallPrimes, jumpPower p ∣ d := by
    intro d hd h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨orderR_pos _ _, (remaining_order hp hr).resolve_left h⟩
  have b := order_tail (E.filter (M < ·)) Paper.prefix_modulus_pos
    (fun _ he => (Finset.mem_filter.mp he).2)
  have c := extra_tail (E.filter (fun d => ¬M < d)) smallPrimes jumpPower smallPrimes_card
    jumpPower_large (fun d hd => h d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
  have a := add_le_add b c
  rw [Finset.sum_filter_add_sum_filter_not] at a
  exact a

theorem m_window : M^2 ≤ T₄₄ := by
  refine (Nat.pow_le_pow_left Paper.modulus_bound 2).trans ?_
  unfold Selection.pow10
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide : 160000*2 ≤ 680000)

def level (A B : Finset Vector9) (i : ℕ) (t : Tags (J^i)) (e : ℕ) :=
  mainTerm A B (M*e) i t / (s i:ℝ)^17

theorem level_one (A B : Finset Vector9) (i : ℕ) (t : Tags (J^i)) :
    level A B i t 1 = mainTerm A B M i t / (s i:ℝ)^17 := by
  rw [level,Nat.mul_one]

theorem one_good : 1 ∈ goodParts M :=
  goodParts_mem.mpr ⟨by decide,Paper.prefix_modulus_pos,Nat.coprime_one_left _⟩

theorem peak_exists (A B : Finset Vector9) (i : ℕ) (t : Tags (J^i)) :
    ∃ e ∈ goodParts M, ∀ j ∈ goodParts M, level A B i t j ≤ level A B i t e :=
  Finset.exists_max_image _ _ ⟨1,one_good⟩

variable {C : List Vector9} {i : ℕ} {x y : Space} {t : Tags (J^i)}

theorem level_lower (h : C.Sublist Paper.A) (hi : i < 16)
    (hx : x ∈ (empirical h).good i t) (hy : y ∈ (empirical h).good i t)
    (hne : ‖x‖ = ‖y‖) (ho : ⟪x,y⟫ = 0) :
    lambda * (41/10^18) ≤ level (nearby C i t x).toFinset (nearby C i t y).toFinset i t 1 := by
  rw [level_one,le_div_iff₀ (pow_pos (s_pos i) 17)]
  exact mainTerm_lower h hi hx hy hne ho

theorem level_compare (C : List Vector9) (hi : i < 16)
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (ho : ⟪x,y⟫ = 0) (t : Tags (J^i))
    {e : ℕ} (he : e ∈ goodParts M) :
    let F := level (nearby C i t x).toFinset (nearby C i t y).toFinset i t
    (N₄₄:ℝ) * (F e - F 1 - lambda * (100 / 10^35)) ≤
      (LocalCount.compareCost M (invS i):ℝ) * lambda := by
  obtain ⟨ep,em,_⟩ := goodParts_mem.mp he
  have hs := s_pos i
  dsimp only
  rw [level_one]
  exact Centered.comparison (C := C) hi
    (small_ball_core hx (Metric.mem_ball_self hs)) (small_ball_core hy (Metric.mem_ball_self hs))
    ho ep em t

end FiniteBorsuk.Height
