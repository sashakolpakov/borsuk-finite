import FiniteBorsuk.HeightCenteredExpansion
import FiniteBorsuk.HeightCenteredMass

/-!
# Pointwise replacement on retained arcs

The real phase is evaluated at t and the integer phase at r+t/N².
Their difference after normalization is bounded by the quadratic
cube error times the two normalized masses.
-/

noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open RealTransfer.Arc HeightArc HeightArc.Smooth
attribute [local instance] Sieve.vectorEq

private theorem position_dot (N : ℝ) (x y : Vector9) :
    ⟪position N x, position N y⟫ = (dot x y:ℝ)/N^2 := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    dot_sum,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (x j:ℝ)/N*((y j:ℝ)/N) = _
  rw [div_mul_div_comm,Int.cast_mul,sq]

private theorem split_phase (x y : Vector9) (r : Center) (N t : ℝ) :
    Sampling.wave (dot x y) ((r.val:ℝ) + t/N^2) =
      Sampling.wave (dot x y) (r.val:ℝ) * osc (t*⟪position N x,position N y⟫) := by
  simp only [position_dot,Sampling.wave,fourier_coe_apply,Complex.ofReal_one,div_one,
    osc,← Complex.exp_add]
  push_cast
  ring_nf

private theorem numerator {N : ℝ} {A B : Finset Vector9} {L : ℕ} (r : Center) (t : ℝ) {E : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B,
      ‖atom L N x y t - ((((L:ℝ)/N)^9:ℝ):ℂ)^2 *
        osc (t * ⟪position N x,position N y⟫)‖ ≤ E * (((L:ℝ)/N)^9)^2) :
    ‖localSum A B ((r.val:ℝ) + t/N^2) * ((((L:ℝ)/N)^9:ℝ):ℂ)^2 -
      (∑ x ∈ A, ∑ y ∈ B, Sampling.wave (dot x y) (r.val:ℝ) * atom L N x y t)‖ ≤
      A.card * (B.card:ℝ) * (E * (((L:ℝ)/N)^9)^2) := by
  simp only [localSum,Finset.sum_mul,← Finset.sum_sub_distrib]
  trans ∑ _x ∈ A, ∑ _y ∈ B, E * (((L:ℝ)/N)^9)^2
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_))
    rw [split_phase,mul_assoc,← mul_sub,norm_mul,wave_norm,one_mul,mul_comm (osc _),norm_sub_rev]
    exact h x hx y hy
  simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc,le_refl]

private theorem normalize {U W : ℂ} {V R a b E : ℝ} (hv : 0 < V) (hr : 0 < R)
    (h : ‖U * (V:ℂ)^2 - W‖ ≤ a*b*(E*V^2)) :
    ‖U / (R:ℂ)^2 - W / ((V*R:ℝ):ℂ)^2‖ ≤ a/R * (b/R) * (E) := by
  have eq : U / (R:ℂ)^2 - W / ((V*R:ℝ):ℂ)^2 =
      (U * (V:ℂ)^2 - W) / ((V*R:ℝ):ℂ)^2 := by
    rw [Complex.ofReal_mul]
    have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp <;> ring
  rw [eq,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg (mul_pos hv hr).le]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp <;> ring

theorem grid_cross_bound {A B : Finset Vector9} {i L : ℕ} {o p : Tags (J^i)}
    (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (ha : ∀ x ∈ A, inClass i x o) (hb : ∀ y ∈ B, inClass i y p)
    (hx : ∀ x ∈ A, ‖position N₄₄ x‖ ≤ 1)
    (hy : ∀ y ∈ B, ∀ w ∈ centerCube L N₄₄ y, ‖w‖ ≤ 1)
    (r : Center) (hq : r.val.den ∣ L) (t : ℝ) :
    ‖localSum A B ((r.val:ℝ) + t/(N₄₄:ℝ)^2) / ((rho i*(N₄₄:ℝ)^9:ℝ):ℂ)^2 -
      gridCross A B L i o p r t‖ ≤
      ((A.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) * ((B.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) *
        (144*((L:ℝ)/N₄₄*t)^2) := by
  have e (o : Tags (J^i)) : ((sites L i o).card:ℂ) = ((((L:ℝ)/N₄₄)^9 * (rho i * (N₄₄:ℝ)^9):ℝ):ℂ) := by
    rw [← sites_mass hi hL d o,Complex.ofReal_natCast]
  rw [grid_expansion hL d ha hb r hq,e o,e p,←sq]
  exact normalize (pow_pos (div_pos (Nat.cast_pos.mpr hL) real_height_pos) _)
    (mul_pos (rho_pos _) (pow_pos real_height_pos _))
    (numerator (L:=L) (N:=N₄₄) r t (fun x hu y hv => two_cubes real_height_pos (hx x hu) (hy y hv) t))

theorem grid_linear_bound {A B : Finset Vector9} {i L : ℕ} {o p : Tags (J^i)}
    (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (ha : ∀ x ∈ A, inClass i x o) (hb : ∀ y ∈ B, inClass i y p)
    (hx : ∀ x ∈ A, ‖position N₄₄ x‖ ≤ 1)
    (hy : ∀ y ∈ B, ∀ w ∈ centerCube L N₄₄ y, ‖w‖ ≤ 1)
    (r : Center) (hq : r.val.den ∣ L) (t : ℝ) :
    ‖localSum A B ((r.val:ℝ) + t/(N₄₄:ℝ)^2) / ((rho i*(N₄₄:ℝ)^9:ℝ):ℂ)^2 -
      gridCross A B L i o p r t‖ ≤
      ((A.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) * ((B.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) *
        (24*((L:ℝ)/N₄₄)*|t|) := by
  have e (o : Tags (J^i)) : ((sites L i o).card:ℂ) = ((((L:ℝ)/N₄₄)^9 * (rho i * (N₄₄:ℝ)^9):ℝ):ℂ) := by
    rw [← sites_mass hi hL d o,Complex.ofReal_natCast]
  rw [grid_expansion hL d ha hb r hq,e o,e p,←sq]
  exact normalize (pow_pos (div_pos (Nat.cast_pos.mpr hL) real_height_pos) _)
    (mul_pos (rho_pos _) (pow_pos real_height_pos _))
    (numerator (L:=L) (N:=N₄₄) r t (fun x hu y hv => linear_cubes real_height_pos (hx x hu) (hy y hv) t))

theorem grid_bound {A B : Finset Vector9} {i L : ℕ} {o : Tags (J^i)}
    (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (ha : ∀ x ∈ A, inClass i x o) (hb : ∀ y ∈ B, inClass i y o)
    (hx : ∀ x ∈ A, ‖position N₄₄ x‖ ≤ 1)
    (hy : ∀ y ∈ B, ∀ w ∈ centerCube L N₄₄ y, ‖w‖ ≤ 1)
    (r : Center) (hq : r.val.den ∣ L) (t : ℝ) :
    ‖localSum A B ((r.val:ℝ) + t/(N₄₄:ℝ)^2) / ((rho i*(N₄₄:ℝ)^9:ℝ):ℂ)^2 -
      gridSum A B L i o r t‖ ≤
      ((A.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) * ((B.card:ℝ)/(rho i*(N₄₄:ℝ)^9)) *
        (144*((L:ℝ)/N₄₄*t)^2) := by
  rw [← gridCross_same]
  exact grid_cross_bound hi hL d ha hb hx hy r hq t

theorem trim_norm {x : Vector9} (hx : trimmed M N₄₄ T₄₄ x) :
    ‖position N₄₄ x‖ ≤ 1 :=
  hx.2.trans (sub_le_self _ (by positivity))

theorem trim_shell {L : ℕ} (hL : L ≤ M*T₄₄)
    {v : Vector9} (hv : trimmed M N₄₄ T₄₄ v) {w : Space} (hw : w ∈ centerCube L N₄₄ v) :
    w ∈ shell := by
  have he : (L:ℝ) ≤ (M:ℝ)*T₄₄ := by exact_mod_cast hL
  have hb := div_le_div_of_nonneg_right he real_height_pos.le
  rw [mul_div_right_comm] at hb
  have hm := center_distance L real_height_pos hw
  have hd := abs_le.mp ((abs_norm_sub_norm_le w (position N₄₄ v)).trans hm)
  have hn : 0 ≤ (L:ℝ)/N₄₄ := by positivity
  exact ⟨by linarith only [hd.1,hb,hn,hv.1], by linarith only [hd.2,hb,hn,hv.2]⟩

private theorem budget {a b s L M q N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 4*s^9) (hb' : b ≤ 4*s^9) (hl : 0 ≤ L) (hle : L ≤ M*q)
    (hn : 0 < N) (t : ℝ) :
    a * b * (144*(L/N*t)^2) ≤ 8000*s^18*(M*q*t/N)^2 := by
  have a' := mul_le_mul ha' hb' hb (ha.trans ha')
  have u : (L/N*t)^2 ≤ (M*q*t/N)^2 := by
    rw [div_mul_eq_mul_div,div_pow,div_pow,mul_pow,mul_pow (M*q) t]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hle 2) (sq_nonneg _)) (sq_nonneg _)
  calc
    _ ≤ (4*s^9)*(4*s^9)*(144*(M*q*t/N)^2) :=
      mul_le_mul a' (mul_le_mul_of_nonneg_left u (by norm_num))
        (by positivity) (mul_self_nonneg _)
    _ = 2304*s^18*(M*q*t/N)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2304:ℝ) ≤ 8000) (by positivity)) (sq_nonneg _)

theorem nearby_replacement {C : List Vector9} (h : C.Sublist Paper.A)
    {i : ℕ} (hi : i < 16) (o : Tags (J^i)) (x y : Space) (r : Center)
    (hr : r.val.den ≤ T₄₄) (t : ℝ) :
    ‖localSum (nearby C i o x).toFinset (nearby C i o y).toFinset
        ((r.val:ℝ) + t/(N₄₄:ℝ)^2) / ((rho i*(N₄₄:ℝ)^9:ℝ):ℂ)^2 -
      gridSum (nearby C i o x).toFinset (nearby C i o y).toFinset
        (Nat.lcm M r.val.den) i o r t‖ ≤
      8000*(s i:ℝ)^18*((M:ℝ)*r.val.den*t/N₄₄)^2 := by
  let L := Nat.lcm M r.val.den
  have hp := Paper.prefix_modulus_pos
  have hL : 0 < L := Nat.lcm_pos_iff.mpr ⟨hp,r.val.den_pos⟩
  have le : L ≤ M*r.val.den :=
    Nat.le_of_dvd (Nat.mul_pos hp r.val.den_pos) (Nat.lcm_dvd_mul _ _)
  have hu := le.trans (Nat.mul_le_mul_left M hr)
  have ht (x : Space) : ∀ v ∈ (nearby C i o x).toFinset, inClass i v o :=
    fun _ hv => nearby_tag h hi (List.mem_toFinset.mp hv)
  have hm (x : Space) : ∀ v ∈ (nearby C i o x).toFinset, trimmed M N₄₄ T₄₄ v :=
    fun _ hv => (mem_nearby.mp (List.mem_toFinset.mp hv)).2.1
  refine (grid_bound hi.le hL (Nat.dvd_lcm_left _ _) (ht x) (ht y)
    (fun v hv => trim_norm (hm x v hv))
    (fun v hv _ hw => (trim_shell hu (hm y v hv) hw).2) r (Nat.dvd_lcm_right _ _) t).trans ?_
  have hρ := rho_pos i
  exact budget (by positivity) (by positivity) (nearby_count h hi o x) (nearby_count h hi o y)
    (Nat.cast_nonneg L) (by exact_mod_cast le) real_height_pos t

end FiniteBorsuk.Height.Centered
