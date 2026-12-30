import FiniteBorsuk.HeightKernelNorm
import FiniteBorsuk.HeightOrders
import FiniteBorsuk.HeightArcKernel

/-! Individual estimate for a retained rational center and summation
over a union of fibers of the multiplication-by-R² map. -/
noncomputable section
open PointCount Scales SieveData Configuration
open scoped Classical
namespace FiniteBorsuk.Height
open RealTransfer.Arc HeightArc
attribute [local instance] Sieve.vectorEq

private theorem decay {q : ℕ} {u c : ℝ} (hq : 0 < q) (hc : 0 ≤ c)
    (h : (q:ℝ)^7*u^2 ≤ c*c) :
    u ≤ c * (1 / Real.sqrt ((q:ℝ)^7)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hc
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm,sq c]
  exact h

variable {i L : ℕ} {x y : Space} {A B : Finset Vector9}

theorem residual_bound (hi : i < 16) (o : Tags (J^i)) (u : Center)
    (hL : 0 < L) (d : M ∣ L) (du : u.val.den ∣ L)
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (ha : Supported A L i x) (hb : Supported B L i y) :
    ‖contribution A B L i o u‖ ≤
      80*128*(s i:ℝ)^17 * (1 / Real.sqrt ((orderR (J^i) u:ℝ)^7)) := by
  let K := fun a b => Sampling.wave (dot a b) (u.val:ℝ)
  have op : operator (sites L i o) (sites L i o) K ((reduced u (J^i):ℝ)^7)
      ((sites L i o).card:ℝ) := arithmetic_l2 u hL d du hi (Prefix.digits o) 0
  have h := mean_kernel_sq hL d hi.le hx hy ha hb
    (by positivity : 0 ≤ (reduced u (J^i):ℝ)^7) o o K
    (fun _ _ f g => cross_sq (by positivity) op f g)
  have hs := s_pos i
  have h' := decay (reduced_pos u (J^i)) (by positivity : 0 ≤ 80 * (s i:ℝ)^17)
    (h.trans (mul_le_mul_of_nonneg_left (joint_mass_le hL hx hy ha hb o o) (by positivity)))
  have eq : contribution A B L i o u = averagedKernel A B L i o o K := by
    unfold contribution
    rw [sq]
    rfl
  rw [eq]
  exact h'.trans ((mul_le_mul_of_nonneg_left (order_decay (R := J^i) u)
    (by positivity : 0 ≤ 80 * (s i:ℝ)^17)).trans_eq (by ring))

theorem lcm_budget {T : ℕ} {u : Center} (ht : u ∈ upTo T) :
    Nat.lcm M u.val.den ≤ M*T :=
  (Nat.le_of_dvd (Nat.mul_pos Paper.prefix_modulus_pos u.val.den_pos)
    (Nat.lcm_dvd_mul _ _)).trans (Nat.mul_le_mul_left _ ((mem_upTo T u).mp ht))

private theorem grid_bounds {T : ℕ} {G : Finset Center} (hg : G ⊆ upTo T)
    (u : Center) (hu : u ∈ G) : Nat.lcm M u.val.den ≤ M*T :=
  lcm_budget (hg hu)

theorem residual_sum {C : List Vector9} (hi : i < 16) (o : Tags (J^i))
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    {G : Finset Center} (hg : G ⊆ upTo T₄₄) :
    ‖∑ u ∈ G, contribution (nearby C i o x).toFinset (nearby C i o y).toFinset
      (Nat.lcm M u.val.den) i o u‖ ≤
      ((J:ℝ)^i)^2 * (s i:ℝ)^17 * (80 * 128 *
        ∑ d ∈ G.image (orderR (J^i)), 1/Real.sqrt ((d:ℝ)^5)) := by
  have hs := s_pos i
  refine le_trans (norm_sum_le _ _) ?_
  have f (u) (hu : u ∈ G) :=
    let lp := Nat.lcm_pos Paper.prefix_modulus_pos u.val.den_pos
    let hl := grid_bounds (T := T₄₄) (G := G) hg u hu
    residual_bound hi o u lp (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _) hx hy
      (near_supported (C := C) hi lp hl o x) (near_supported (C := C) hi lp hl o y)
  refine (Finset.sum_le_sum f).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (order_sum (pow_pos Paper.J_pos i) G)
    (by positivity : 0 ≤ 80*128*(s i:ℝ)^17)).trans_eq ?_
  rw [Nat.cast_pow]
  ring

end FiniteBorsuk.Height
