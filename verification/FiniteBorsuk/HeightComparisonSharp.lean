import FiniteBorsuk.HeightLosses

/-!
# The absolute grid comparison in §7.3

Both grids use the very same atoms, even if neither modulus divides
the other.  Compare both to the sum at frequency zero before averaging
over the common old residue classes.
-/

noncomputable section
open PointCount SieveData Configuration Scales Selection
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open RealTransfer.Arc HeightArc HeightArc.Smooth
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

variable {i L Q : ℕ} {x y : Space}

private theorem spread_coeff {s a b l m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 4*s^9) (hb' : b ≤ 4*s^9) (hl : 0 ≤ l) (hle : l ≤ m^2)
    (hn : 0 < n) (t : ℝ) :
    a*b*(24*(l/n)*|t|) ≤ 384*s^18*m^2/n*|t| := by
  calc
    _ ≤ (4*s^9)*(4*s^9)*(24*(m^2/n)*|t|) := by
      have hs := ha.trans ha'
      gcongr
    _ = _ := by ring

private theorem window_of_sq (h : L ≤ M^2) : L ≤ M*T₄₄ :=
  (h.trans m_window).trans (Nat.le_mul_of_pos_left _ Paper.prefix_modulus_pos)

private theorem spread_bound (hi : i < 16) (hL : 0 < L) (d : M ∣ L) (hl : L ≤ M^2)
    (C : List Vector9) (u : Tags (J^i)) (x y : Space) (o p : Tags (J^(i+1))) (t : ℝ) :
    ‖unspread (nearby C i u x).toFinset (nearby C i u y).toFinset (i+1) o p t -
      transform (siteField (nearby C i u x).toFinset L (i+1) o)
        (siteField (nearby C i u y).toFinset L (i+1) p) t‖ ≤
      384*(s i:ℝ)^18*(M:ℝ)^2/N₄₄ * |t| := by
  rw [← zero_grid hL d]
  let O : Center := ⟨0,le_rfl,zero_lt_one⟩
  have hq : O.val.den ∣ L := by simp [O]
  have hr := rho_pos (i+1)
  exact (grid_linear_bound (i:=i+1) hi hL d (select_class _ o) (select_class _ p)
    (fun _ hv => trim_norm (selected_trim hv))
    (fun _ hv _ hw => (trim_shell (window_of_sq hl) (selected_trim hv) hw).2)
    O hq t).trans (spread_coeff (by positivity) (by positivity)
      (selected_count hi hi C x u o) (selected_count hi hi C y u p)
      (Nat.cast_nonneg L) (by exact_mod_cast hl) real_height_pos t)

private def budget (s m n : ℝ) :=
  2000*s^18*m^2*(cutoff s)^2/n + 100*s^10*(cutoff s)^((-7:ℝ)/2)

private theorem budget_eq {s : ℝ} (hs : 0 < s) (m n : ℝ) :
    budget s m n = 2000*s^18*m^2*(cutoff s)^2/n + 100*s^17/10^35 := by
  have he : cutoff s = ((10:ℝ)^5/s)^2 := by unfold cutoff; rw [div_pow,← pow_mul]
  unfold budget
  congr 1
  rw [neg_div,Real.rpow_neg (cutoff_pos hs).le,he,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ (10:ℝ)^5/s)]
  rw [show ((2:ℕ):ℝ)*(7/2) = (7:ℕ) by norm_num,Real.rpow_natCast,
    div_pow,← pow_mul,inv_div]
  ring

private theorem enlarge_budget {s n : ℝ} (hs : 0 < s) (hn : 0 < n) (m : ℝ) :
    2*(768*s^18*m^2/n)*(cutoff s)^2 + 100*s^17/10^35 ≤ budget s m n := by
  rw [budget_eq hs]
  apply add_le_add_left
  calc
    _ = 1536*s^18*m^2*(cutoff s)^2/n := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem main_compare (hi : i < 16) (hp : Position (s i) x y)
    (hL : 0 < L) (d : M ∣ L) (hl : L ≤ M^2)
    (hQ : 0 < Q) (dq : M ∣ Q) (hq : Q ≤ M^2)
    (C : List Vector9) (t : Tags (J^i)) :
    mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset L i t -
      mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset Q i t ≤
        lambda * budget (s i) M N₄₄ := by
  let F (D : ℕ) (u v : Tags J) := pairMass incidence
    (childMean (nearby C i t x).toFinset D i t u) (childMean (nearby C i t y).toFinset D i t v)
  have he : digitLaw.total (fun u v => F L u v - F Q u v) ≤
      digitLaw.total (fun _ _ => budget (s i) M N₄₄) := by
    apply digitLaw.mono
    intro u v
    have hs := s_pos i
    apply le_trans _ (enlarge_budget hs real_height_pos M)
    refine local_comparison hp (site_local hi hL d (window_of_sq hl) _ _ _ _)
      (site_local hi hL d (window_of_sq hl) _ _ _ _)
      (site_local hi hQ dq (window_of_sq hq) _ _ _ _)
      (site_local hi hQ dq (window_of_sq hq) _ _ _ _) (by positivity) ?_
    intro z
    have a := spread_bound hi hL d hl C t x y (extend J i (t,u)) (extend J i (t,v)) z
    have b := spread_bound hi hQ dq hq C t x y (extend J i (t,u)) (extend J i (t,v)) z
    rw [norm_sub_rev] at a
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a b).trans_eq (by ring))
  rw [digitLaw.sub (F L) (F Q),digitLaw.const] at he
  exact he

private theorem precision {a n m : ℝ} (ha : 0 < a) (hn : 0 < n)
    (h : 10^26*(2000*10^20*a^3*m^2) ≤ n) :
    budget a⁻¹ m n < (a⁻¹)^17/10^25 := by
  have h' : 2000*10^20*a^3*m^2/n ≤ 1/10^26 := by
    rw [div_le_div_iff₀ hn (by norm_num),one_mul,mul_comm]
    exact h
  rw [budget_eq (by positivity)]
  calc
    _ = (2000*10^20*a^3*m^2/n + 100/10^35)*(a⁻¹)^17 := by
      unfold cutoff
      field_simp
    _ < (1/10^25)*(a⁻¹)^17 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact (add_le_add_left h' _).trans_lt (by norm_num)
    _ = _ := by ring

/-- Absolute comparison at any two allowed multiples, with the explicit
cutoff and the strict decimal precision in the manuscript. -/
theorem comparison_sharp (hi : i < 16) (hx : x ∈ shell) (hy : y ∈ shell) (ho : ⟪x,y⟫ = 0)
    (hL : 0 < L) (d : M ∣ L) (hl : L ≤ M^2)
    (hQ : 0 < Q) (dq : M ∣ Q) (hq : Q ≤ M^2)
    (C : List Vector9) (t : Tags (J^i)) :
    let W := cutoff (s i)
    let P := mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset
    let E := 2000*(s i:ℝ)^18*(M:ℝ)^2*W^2/N₄₄ + 100*(s i:ℝ)^10*W^((-7:ℝ)/2)
    |P L i t - P Q i t|/lambda ≤ E ∧ E < (s i:ℝ)^17/10^25 := by
  have hp := Position.of_shell (s_pos i) (s_tiny i) ho hx.1 hx.2 hy.1 hy.2
  have hpos : 0 < lambda := lt_of_lt_of_le (by norm_num) lambda_lower
  constructor
  · rw [div_le_iff₀' hpos]
    exact abs_sub_le_iff.mpr ⟨main_compare hi hp hL d hl hQ dq hq C t,
      main_compare hi hp hQ dq hq hL d hl C t⟩
  · obtain ⟨_,hr,ha,_⟩ := scale_bounds J_upper hi
    have h := (LocalCount.decimal_bounds (N:=N₄₄) Paper.modulus_bound hr ha le_rfl).2.2.2
    have hb := Nat.cast_le (α:=ℝ) |>.mpr h
    conv_lhs at hb =>
      simp only [LocalCount.compareCost,pow10,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact precision (Nat.cast_pos.mpr (invS_pos i)) real_height_pos hb

end FiniteBorsuk.Height.Centered
