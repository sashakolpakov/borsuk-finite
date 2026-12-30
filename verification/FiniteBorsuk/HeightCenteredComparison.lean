import FiniteBorsuk.HeightCenteredCutoff
import FiniteBorsuk.HeightCenteredNearby
import FiniteBorsuk.HeightMainTerm
import PointCount.LocalCount

/-!
# Local real densities on grids at multiples of M

Selecting a residue class is independent of the grid modulus.
Only the shape of the cube replacing an integer atom changes.
-/

noncomputable section
open PointCount SieveData Configuration Scales Prefix MeasureTheory Metric Set
open scoped Classical
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth
attribute [local instance] Sieve.vectorEq

def selectAtoms (A : Finset Vector9) (j : ℕ) (o : Tags (J^j)) :=
  A.filter fun v => inClass j v o

variable {i j L : ℕ} {o : Tags (J^j)} {A : Finset Vector9}

theorem select_class (A : Finset Vector9) (o : Tags (J^j)) :
    ∀ v ∈ selectAtoms A j o, inClass j v o := fun _ hv => (Finset.mem_filter.mp hv).2

theorem site_rep (hL : 0 < L) (d : M ∣ L) (A : Finset Vector9) (o : Tags (J^j)) :
    siteField A L j o = field (selectAtoms A j o) L N₄₄ (sites L j o).card := by
  have hm (v : Vector9) : wrap 0 L v ∈ sites L j o ↔ inClass j v o := by
    rw [sites,HeightArc.mem_permitted,and_iff_right (wrap_inside hL _ _)]
    exact (InPrefix.periodic ((wrap_cong 0 L v).down (Int.natCast_dvd_natCast.mpr d))).symm
  funext z
  rw [siteField,field_sum]
  simp only [occupancy,field_sum,Nat.cast_one,div_one,residuePart]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  have e : A.filter (fun v => wrap 0 L v ∈ sites L j o) = selectAtoms A j o := by
    ext v
    rw [selectAtoms,Finset.mem_filter,Finset.mem_filter,hm]
  rw [e]

theorem site_mass (hj : j ≤ 16) (hL : 0 < L) (d : M ∣ L)
    (A : Finset Vector9) (o : Tags (J^j)) :
    (∫ z, siteField A L j o z) =
      ((selectAtoms A j o).card:ℝ) / (rho j * (N₄₄:ℝ)^9) := by
  rw [site_rep hL d,field_mass _ _ real_height_pos,sites_mass hj hL d, mul_comm _ (((L:ℝ)/N₄₄)^9)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (div_pos (Nat.cast_pos.mpr hL) real_height_pos).ne')

variable {C : List Vector9} {x : Space} {u : Tags (J^i)}

theorem selected_mem {v : Vector9}
    (h : v ∈ selectAtoms (nearby C i u x).toFinset j o) : v ∈ nearby C i u x :=
  List.mem_toFinset.mp (Finset.mem_filter.mp h).1

theorem selected_trim {v : Vector9}
    (h : v ∈ selectAtoms (nearby C i u x).toFinset j o) : trimmed M N₄₄ T₄₄ v :=
  (mem_nearby.mp (selected_mem h)).2.1

theorem site_local (hi : i < 16) (hL : 0 < L) (d : M ∣ L) (hle : L ≤ M*T₄₄)
    (C : List Vector9) (x : Space) (u : Tags (J^i)) (o : Tags (J^j)) :
    Local i x (siteField (nearby C i u x).toFinset L j o) := by
  let A := (nearby C i u x).toFinset
  have aux {z : Space} (h : siteField A L j o z ≠ 0) :
      z ∈ closedBall x (1.01*s i) ∧ z ∈ shell := by
    rw [site_rep hL d,field] at h
    have he : (hits (selectAtoms A j o) L N₄₄ z).Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty.mp h',Finset.card_empty,Nat.cast_zero,zero_div] at h
      exact h rfl
    obtain ⟨v,hv⟩ := he
    obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hv
    exact ⟨cube_nearby hi hle (selected_mem hs) hw,trim_shell hle (selected_trim hs) hw⟩
  exact ⟨site_measurable _ _ _ _,site_range hL _ _ _,
    fun z hz => Classical.byContradiction fun h => hz (aux h).1,
    fun z hz => Classical.byContradiction fun h => hz (aux h).2⟩

theorem selected_count (hi : i < 16) (hj : j ≤ 16)
    (C : List Vector9) (x : Space) (u : Tags (J^i)) (o : Tags (J^j)) :
    ((selectAtoms (nearby C i u x).toFinset j o).card:ℝ) / (rho j * (N₄₄:ℝ)^9) ≤
      4*(s i:ℝ)^9 := by
  have hm := Paper.prefix_modulus_pos
  have d : M ∣ M := dvd_refl _
  have hl := site_local hi hm d (Nat.le_mul_of_pos_right _ window_one) C x u o
  rw [← site_mass hj hm d]
  have b := (limited (μ:=volume) (D:=closedBall x (1.01*s i)) (b:=1)
    measurableSet_closedBall measure_closedBall_lt_top.ne hl.meas.aestronglyMeasurable
    (fun z => by rw [Real.norm_of_nonneg (hl.range z).1]; exact (hl.range z).2) hl.near).2
  rw [Real.norm_eq_abs,one_mul] at b
  exact (le_abs_self _).trans (b.trans (local_volume i x))

end FiniteBorsuk.Height.Centered

end

/-!
# Comparing two grids for the same child classes

Use the rational center zero in the expansion. At this center the
averages over the two independently chosen classes factor. Each
modulus gives a different approximation to exactly the same sum.
-/

noncomputable section
open PointCount SieveData Configuration Scales
open scoped Classical
namespace FiniteBorsuk.Height.Centered
open RealTransfer.Arc HeightArc HeightArc.Smooth MeasureTheory
attribute [local instance] Sieve.vectorEq

private def origin : Center := ⟨0, le_rfl, zero_lt_one⟩

private theorem zero_wave (n : ℤ) : Sampling.wave n (origin.val:ℝ) = 1 := by
  simp [Sampling.wave,origin,fourier_coe_apply]

private theorem zero_den : origin.val.den = 1 := by simp [origin]

private theorem field_scale (A B : Finset Vector9) (L d e : ℕ) (t : ℝ) :
    transform (field A L N₄₄ d) (field B L N₄₄ e) t =
      (∑ x ∈ A, ∑ y ∈ B, atom L N₄₄ x y t) / ((d:ℂ)*e) := by
  rw [← field_expansion,transform,localIntegral,localIntegral,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [field,complexify,Nat.cast_one,div_one,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [mul_assoc,div_mul_div_comm,← mul_div_assoc,← mul_assoc]

variable {i j L : ℕ} {C : List Vector9} {u : Tags (J^i)}

theorem zero_grid (hL : 0 < L) (d : M ∣ L) (A B : Finset Vector9)
    (o p : Tags (J^j)) (t : ℝ) :
    gridCross (selectAtoms A j o) (selectAtoms B j p) L j o p origin t =
      transform (siteField A L j o) (siteField B L j p) t := by
  have hq : origin.val.den ∣ L := by rw [zero_den]; exact one_dvd _
  rw [grid_expansion hL d (select_class _ _) (select_class _ _) origin hq,
    site_rep hL d A,site_rep hL d B,field_scale]
  simp only [zero_wave,one_mul]

def unspread (A B : Finset Vector9) (j : ℕ) (o p : Tags (J^j)) (t : ℝ) :=
  localSum (selectAtoms A j o) (selectAtoms B j p)
    ((origin.val:ℝ) + t/(N₄₄:ℝ)^2) / ((rho j*(N₄₄:ℝ)^9:ℝ):ℂ)^2

private theorem coeff {s a b L m N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 4*s^9) (hb' : b ≤ 4*s^9) (hL : 0 ≤ L)
    (hle : L ≤ m^2) (hn : 0 < N) (t : ℝ) :
    a * b * (24 * (L/N)*|t|) ≤ 384*s^18*m^2/N * |t| := by
  have hm := mul_le_mul ha' hb' hb (ha.trans ha')
  have hs := div_le_div_of_nonneg_right hle hn.le
  exact (mul_le_mul hm
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 24))
      (abs_nonneg t)) (by positivity) (mul_self_nonneg _)).trans_eq (by ring)

private theorem one_grid (hi : i < 16) (hj : j ≤ 16) (hL : 0 < L)
    (d : M ∣ L) (le : L ≤ M^2) (hu : L ≤ M*T₄₄)
    (C : List Vector9) (u : Tags (J^i)) (x y : Space) (o p : Tags (J^j)) (t : ℝ) :
    ‖unspread (nearby C i u x).toFinset (nearby C i u y).toFinset j o p t -
      transform (siteField (nearby C i u x).toFinset L j o)
        (siteField (nearby C i u y).toFinset L j p) t‖ ≤
      384*(s i:ℝ)^18*(M:ℝ)^2/N₄₄ * |t| := by
  rw [← zero_grid hL d]
  refine (grid_linear_bound hj hL d (select_class _ _) (select_class _ _)
    (fun _ hv => trim_norm (selected_trim hv))
    (fun _ hv _ hw => (trim_shell hu (selected_trim hv) hw).2)
    origin (by rw [zero_den]; exact one_dvd _) t).trans ?_
  have hρ := rho_pos j
  exact coeff (by positivity) (by positivity) (selected_count hi hj C x u o)
    (selected_count hi hj C y u p) (Nat.cast_nonneg L) (by exact_mod_cast le) real_height_pos t

private theorem M_le_window : M ≤ T₄₄ :=
  Paper.modulus_bound.trans (Nat.pow_le_pow_right (by decide : 0 < 10)
    (by decide : 160000 ≤ 680000))

theorem grid_comparison (hi : i < 16) (hj : j ≤ 16)
    {x y : Space} (pos : Position (s i) x y)
    (hL : 0 < L) (d : M ∣ L) (le : L ≤ M^2)
    (C : List Vector9) (u : Tags (J^i)) (o p : Tags (J^j)) :
    pairMass incidence (siteField (nearby C i u x).toFinset L j o)
        (siteField (nearby C i u y).toFinset L j p) -
      pairMass incidence (siteField (nearby C i u x).toFinset M j o)
        (siteField (nearby C i u y).toFinset M j p) ≤
      2 * (768*(s i:ℝ)^18*(M:ℝ)^2/N₄₄) * (cutoff (s i))^2 + 100*(s i:ℝ)^17/10^35 := by
  have ht : L ≤ M*T₄₄ := le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ M_le_window)
  have hp := Paper.prefix_modulus_pos
  have hm : M ≤ M*T₄₄ := Nat.le_mul_of_pos_right _ window_one
  have hl : M ≤ M^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hp
  have hs := s_pos i
  refine local_comparison pos (site_local hi hL d ht _ _ _ _) (site_local hi hL d ht _ _ _ _)
    (site_local hi hp (dvd_refl _) hm _ _ _ _) (site_local hi hp (dvd_refl _) hm _ _ _ _)
    (by positivity) (fun t => ?_)
  have a := one_grid hi hj hL d le ht C u x y o p t
  have b := one_grid hi hj hp (dvd_refl _) hl hm C u x y o p t
  rw [norm_sub_rev] at a
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a b).trans_eq (by ring))

end FiniteBorsuk.Height.Centered

end

/-! The normalized comparison for all 1 ≤ e ≤ M in §7.3. -/

noncomputable section
open PointCount SieveData Configuration Scales Selection
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

private theorem rescale {X Y N a m l : ℝ} (hn : 0 < N) (ha : 0 < a) (hl : 0 ≤ l)
    (h : X - Y ≤ l * (2 * (768*(a⁻¹)^18*m^2/N) * (cutoff a⁻¹)^2 + 100*(a⁻¹)^17/10^35)) :
    N*(X/(a⁻¹)^17 - Y/(a⁻¹)^17 - l*(100/10^35)) ≤ 2000*10^20*a^3*m^2*l := by
  rw [← sub_div,← le_div_iff₀' hn, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  refine h.trans ?_
  have e : l * (2 * (768*(a⁻¹)^18*m^2/N) * (cutoff a⁻¹)^2 + 100*(a⁻¹)^17/10^35) =
      (1536*10^20*a^3*m^2*l/N + l*(100/10^35)) * (a⁻¹)^17 := by
    unfold cutoff
    field_simp
    <;> ring
  rw [e]
  gcongr
  norm_num

theorem comparison {C : List Vector9} {i : ℕ} (hi : i < 16)
    {x y : Space} (hx : x ∈ shell) (hy : y ∈ shell) (ho : ⟪x,y⟫ = 0)
    {e : ℕ} (he : 1 ≤ e) (he' : e ≤ M) (t : Tags (J^i)) :
    (N₄₄:ℝ) * (mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset
        (M*e) i t / (s i:ℝ)^17 -
      mainTerm (nearby C i t x).toFinset (nearby C i t y).toFinset M i t / (s i:ℝ)^17 -
      lambda*(100/10^35)) ≤ (LocalCount.compareCost M (invS i):ℝ) * lambda := by
  have hp := Position.of_shell (s_pos i) (s_tiny i) ho hx.1 hx.2 hy.1 hy.2
  let F (L : ℕ) (u v : Tags J) := pairMass incidence
    (childMean (nearby C i t x).toFinset L i t u) (childMean (nearby C i t y).toFinset L i t v)
  let D := 2 * (768*(s i:ℝ)^18*(M:ℝ)^2/N₄₄) * (cutoff (s i))^2 + 100*(s i:ℝ)^17/10^35
  have hl : M*e ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_left _ he'
  have hE : digitLaw.total (fun u v => F (M*e) u v - F M u v) ≤
      digitLaw.total (fun _ _ => D) :=
    digitLaw.mono (fun u v => grid_comparison hi (j:=i+1) hi hp
      (Nat.mul_pos Paper.prefix_modulus_pos he) (dvd_mul_right _ _) hl C t
      (extend J i (t,u)) (extend J i (t,v)))
  rw [digitLaw.sub (F (M*e)) (F M),digitLaw.const] at hE
  have hc : (LocalCount.compareCost M (invS i):ℝ) =
      2000*10^20*(invS i:ℝ)^3*(M:ℝ)^2 := by
    simp only [LocalCount.compareCost,pow10,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hc]
  exact rescale (m:=(M:ℝ)) real_height_pos (Nat.cast_pos.mpr (invS_pos i))
    ((by norm_num : (0:ℝ) ≤ 1/2).trans lambda_lower) hE

end FiniteBorsuk.Height.Centered
