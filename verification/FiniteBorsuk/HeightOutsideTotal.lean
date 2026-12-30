import FiniteBorsuk.HeightOutsideBlock
import FiniteBorsuk.HeightLosses

/-!
Sum all coprime groups against a common upper bound on the real
incidence integral of each grid. The odd denominators give the
factor 1/5 in the final comparison.
-/
noncomputable section
open PointCount SieveData Scales Configuration
open scoped Classical
namespace FiniteBorsuk.Height
open HeightArc
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem outside_factor {d b p a f u : ℝ} (hd : 0 < d) (hb : 0 < b)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hf : f / b ≤ p) (h : d * u^2 ≤ a*(80*b*f)) :
    u ≤ b * Real.sqrt (80*a*p) * (1 / Real.sqrt d) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hd.le,mul_comm,mul_pow,Real.sq_sqrt (by positivity)]
  refine h.trans ?_
  rw [← mul_assoc a]
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp hf)
    (by positivity : 0 ≤ a*(80*b))).trans_eq (by ring)

variable {i e : ℕ} {x y : Space} {C : List Vector9} {p : ℝ}

def outerSum (C : List Vector9) (i : ℕ) (t : Tags (J^i)) (x y : Space) (e : ℕ) :=
  ∑ u ∈ outside ((J^i)^2*J) e,
      contribution (nearby C i t x).toFinset (nearby C i t y).toFinset (M*e) i t u

theorem outside_one_bound (hi : i < 16) (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (he : e ∈ goodParts M) (t : Tags (J^i)) (hp : 0 ≤ p)
    (hle : level (nearby C i t x).toFinset (nearby C i t y).toFinset i t e ≤ p) :
    ‖outerSum C i t x y e‖ ≤
      ((J:ℝ)^i)^2*(s i:ℝ)^17 * Real.sqrt (80*lambda*p) * (1 / Real.sqrt ((e:ℝ)^7)) := by
  obtain ⟨ep,em,cop⟩ := goodParts_mem.mp he
  letI : NeZero e := ⟨ep.ne'⟩
  have pos := Nat.mul_pos Paper.prefix_modulus_pos ep
  have hl : M*e ≤ M*T₄₄ := Nat.mul_le_mul_left _ (em.trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) M).trans m_window))
  have h := outside_sq hi hx hy cop (near_supported (C := C) hi pos hl t x)
    (near_supported (C := C) hi pos hl t y) t
  rw [outerSum,outside_group _ _ hi cop t,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left
    (outside_factor (by positivity : 0 < (e:ℝ)^7) (pow_pos (s_pos i) 17)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans lambda_lower) hp hle h)
    (sq_nonneg ((J:ℝ)^i))) ?_
  exact le_of_eq (mul_assoc _ _ _ |>.symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm))

private theorem sum_odd {E : Finset ℕ} {g : ℕ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ e ∈ E.erase 1, 3000 < e ∧ Odd e)
    (h : ∀ e ∈ E, ‖g e‖ ≤ c * Real.sqrt (80*lambda*p) * (1 / Real.sqrt ((e:ℝ)^7))) :
    ‖∑ e ∈ E.erase 1, g e‖ ≤ c * oddCost p := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun e he => h e (Finset.mem_erase.mp he).2)).trans ?_)
  rw [← Finset.mul_sum,oddCost,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (odd_tail _ hE) (by positivity)

theorem outside_total {E : Finset ℕ} (sub : E ⊆ goodParts M)
    (hl : ∀ e ∈ E.erase 1, 3000 < e ∧ Odd e) (hi : i < 16) (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (t : Tags (J^i)) (hp : 0 ≤ p)
    (hle : ∀ e ∈ goodParts M, level (nearby C i t x).toFinset (nearby C i t y).toFinset i t e ≤ p) :
    ‖∑ e ∈ E.erase 1, outerSum C i t x y e‖ ≤
      ((J:ℝ)^i)^2*(s i:ℝ)^17 * oddCost p := by
  have hs := s_pos i
  exact sum_odd (p := p) (E := E)
    (g := outerSum C i t x y)
    (c := ((J:ℝ)^i)^2*(s i:ℝ)^17) (mul_nonneg (sq_nonneg _) (pow_nonneg hs.le _)) hl
    (fun e he => outside_one_bound (C := C) (e := e) hi hx hy (sub he) t hp (hle e (sub he)))

end FiniteBorsuk.Height
