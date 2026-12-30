import FiniteBorsuk.HeightArcEnlarge
import FiniteBorsuk.HeightGridIntegral
import FiniteBorsuk.HeightCenteredNearby

/-!
Section 7.3 at the paper's height and sieve. The counting measure
and the real inversion use the same residue grid for each center.
-/

noncomputable section
open PointCount SieveData Scales Configuration Set MeasureTheory Metric Filter
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.HeightArc
open Height Height.Centered Smooth RealTransfer.Arc
set_option maxRecDepth 4096
attribute [local instance] Sieve.vectorEq

variable {i L : ℕ} {C : List Vector9} {x y : Space}

private theorem dirichlet_size {s N : ℝ} {T : ℕ} (hn : 0 < N) (hT : 1 ≤ T)
    (h : (T:ℝ)/N ≤ s/10^5) :
    ∃ D : ℕ, 1 ≤ s*N ∧ 2*s*N ≤ D ∧ (D:ℝ) ≤ 3*s*N ∧ 10*T < D := by
  have a : (1:ℝ) ≤ T := by exact_mod_cast hT
  have b := (div_le_iff₀ hn).mp h
  have c : 1 ≤ s*N := by linarith
  let D := ⌈2*s*N⌉₊
  have lo : 2*s*N ≤ (D:ℝ) := Nat.le_ceil _
  have hi : (D:ℝ) < 2*s*N+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨D,c,lo,by linarith,?_⟩
  exact_mod_cast (show 10*(T:ℝ) < D by linarith)

private theorem coord_bound (C : List Vector9) (o : Tags (J^i)) (x : Space) :
    ∃ c : Fin 9 → ℝ, ∀ v ∈ (nearby C i o x).toFinset, ∀ j,
      |(v j:ℝ)/N₄₄-c j| ≤ 1.005*s i := by
  refine ⟨(fun j => x j),fun v hv j => ?_⟩
  have e := (mem_nearby.mp (List.mem_toFinset.mp hv)).2.2.2
  rw [dist_comm,dist_eq_norm] at e
  exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ j).trans e)

private theorem inflate {a s ρ N : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hn : 0 < N)
    (h : a / (ρ*N^9) ≤ 4*s^9) : a ≤ 5*s^9*ρ*N^9 := by
  refine ((div_le_iff₀ (by positivity)).mp h).trans ?_
  rw [← mul_assoc]
  gcongr; norm_num

theorem nearby_bound (h : C.Sublist Paper.A) (hi : i < 16) (o : Tags (J^i)) (x y : Space) :
    ∃ D, ArcBounds (nearby C i o x).toFinset (nearby C i o y).toFinset
      N₄₄ (s i) (rho i) T₄₄ D := by
  obtain ⟨D,size,lo,hu,window⟩ := dirichlet_size real_height_pos window_one
    (grid_tiny hi (Nat.le_mul_of_pos_left T₄₄ Paper.prefix_modulus_pos))
  have hρ := rho_pos i
  have hm := nearby_count h hi o
  exact ⟨D,real_height_pos,s_pos i,hρ,size,lo,hu,window,window_one,
    coord_bound _ _ _,coord_bound _ _ _,inflate (s_pos i) hρ real_height_pos (hm x),
    inflate (s_pos i) hρ real_height_pos (hm y)⟩

theorem occupancy_energy (hi : i < 16) (hL : 0 < L) (hl : L ≤ M*T₄₄)
    (C : List Vector9) (o : Tags (J^i)) (x : Space) (a : Vector9) :
    lpNorm (fun z => (occupancy (nearby C i o x).toFinset L a z : ℂ)) 2 volume ^ 2
      ≤ 5*(s i:ℝ)^9 := by
  let f := fun z => (occupancy (nearby C i o x).toFinset L a z : ℂ)
  have b := occupancy_ball hi hL hl C o x a
  have zero : ∀ z ∉ closedBall x (radius (s i)), ‖f z‖^2 = 0 :=
    fun z hz => by unfold f; rw [b.zero z hz,norm_zero]; norm_num
  have bound (z : Space) : ‖f z‖^2 ≤ 1 := by
    unfold f; rw [occupancy_exact hL]
    split <;> simp
  change lpNorm f 2 volume ^ 2 ≤ _
  rw [Smooth.norm_sq (f:=f) b.measurable.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have hi' : IntegrableOn (fun _ => (1:ℝ)) (closedBall x (radius (s i))) :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi'
    (Eventually.of_forall bound)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,radius,show (101/100:ℝ) = 1.01 by norm_num]
  have hs := s_pos i
  exact (local_volume i x).trans (by gcongr; norm_num)

private theorem position_core (hx : x ∈ core (r i)) (hy : y ∈ core (r i))
    (hp : ⟪x,y⟫ = 0) : Position (s i) x y := by
  have h : (0:ℝ) ≤ 1.01*s i := mul_nonneg (by norm_num) (s_pos i).le
  have a := core_shell hx (mem_closedBall_self h)
  have b := core_shell hy (mem_closedBall_self h)
  exact Position.of_shell (s_pos i) (s_tiny i) hp a.1 a.2 b.1 b.2

theorem nearby_grid (C : List Vector9) (hi : i < 16) (o : Tags (J^i))
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (hp : ⟪x,y⟫ = 0)
    (u : Center) (hu : u.val.den ≤ T₄₄) :
    let A := (nearby C i o x).toFinset
    let B := (nearby C i o y).toFinset
    let L := Nat.lcm M u.val.den
    Integrable (gridSum A B L i o u) ∧
      (∫ w, gridSum A B L i o u w) = contribution A B L i o u ∧
      (∫ w in {t : ℝ | width T₄₄ (s i) u.val.den < |t|}, ‖gridSum A B L i o u w‖)
        ≤ 6400*(s i:ℝ)^17*((J:ℝ)^i)^7/((T₄₄:ℝ)^3*Real.sqrt T₄₄) := by
  let L := Nat.lcm M u.val.den
  have hL : 0 < L := Nat.lcm_pos_iff.mpr ⟨Paper.prefix_modulus_pos,u.val.den_pos⟩
  have hl : L ≤ M*T₄₄ := (Nat.le_of_dvd
    (Nat.mul_pos Paper.prefix_modulus_pos u.val.den_pos) (Nat.lcm_dvd_mul _ _)).trans
    (Nat.mul_le_mul_left M hu)
  have hf := occupancy_ball hi hL hl C o x
  have hg := occupancy_ball hi hL hl C o y
  have t := grid_integral L (fun a => ball_test (hf a) hx)
    (fun b => ball_test (hg b) hy) o u
  refine ⟨t.1,t.2,?_⟩
  exact actual_tail (position_core hx hy hp) hf hg hi (Prefix.digits o) 0
    (fun a _ => occupancy_energy hi hL hl C o x a)
    (fun b _ => occupancy_energy hi hL hl C o y b)
    hL (Nat.dvd_lcm_left _ _) u (Nat.dvd_lcm_right _ _) window_one

private theorem replace_extend {T : ℕ} {s R m N : ℝ}
    (F G : Center → ℝ → ℂ) (H : Center → ℂ)
    (hs : 0 < s) (hr : 0 < R) (hn : 0 < N) (hT : 0 < T)
    (cf : ∀ u, Continuous (F u))
    (grid : ∀ u : Center, u.val.den ≤ T →
      Integrable (G u) ∧ (∫ w, G u w) = H u ∧
      (∫ w in {t : ℝ | width T s u.val.den < |t|}, ‖G u w‖)
        ≤ 6400*s^17*R^7/((T:ℝ)^3 * Real.sqrt T))
    (bound : ∀ u : Center, u.val.den ≤ T → ∀ w, ‖F u w - G u w‖ ≤
      8000*s^18*(m*u.val.den*w/N)^2) :
    ‖windowSum T s F - ∑ u ∈ upTo T, H u‖ ≤
      replacementCost s N m T + extensionCost s R T := by
  have g (u : Center) (hu : u ∈ upTo T) := grid u ((mem_upTo T u).mp hu)
  have e₂ := replace_window (F:=F) (G:=G) (M:=m) (T:=T) hs hn
    (fun u _ => (cf u).integrableOn_Icc)
    (fun u hu => (g u hu).1.integrableOn)
    (fun u hu w _ => bound u ((mem_upTo T u).mp hu) w)
  have e₃ := extend_window (T:=T) (F:=G) (R:=R) hs hr hT
    (fun u hu => (g u hu).1) (fun u hu => (g u hu).2.2)
  have conv : completeSum T G = ∑ u ∈ upTo T, H u :=
    Finset.sum_congr rfl fun u hu => (g u hu).2.1
  rw [← conv]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (windowSum T s G) _).trans (add_le_add e₂ e₃)

theorem nearby_dissection {C : List Vector9} (h : C.Sublist Paper.A) {i : ℕ}
    (hi : i < 16) (o : Tags (J^i)) {x y : Space}
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (hp : ⟪x,y⟫ = 0) :
    let A := nearby C i o x
    let B := nearby C i o y
    ‖(rectangle (Records.orth id) A B : ℂ) / ((rho i^2*(N₄₄:ℝ)^16:ℝ):ℂ) -
      ∑ u ∈ upTo T₄₄, contribution A.toFinset B.toFinset (Nat.lcm M u.val.den) i o u‖
      ≤ minorCost (s i) (rho i) T₄₄ + replacementCost (s i) N₄₄ M T₄₄ +
        extensionCost (s i) ((J:ℝ)^i) T₄₄ := by
  intro A B
  let F := central A.toFinset B.toFinset N₄₄ (rho i)
  let G := fun u : Center => gridSum A.toFinset B.toFinset (Nat.lcm M u.val.den) i o u
  obtain ⟨D,b⟩ := nearby_bound h hi o x y
  have e₁ := minor_total ((nearby_sub C i o x).trans h) ((nearby_sub C i o y).trans h) b
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr Paper.J_pos
  have e₂ := replace_extend (T:=T₄₄) (m:=(M:ℝ)) (R:=(J:ℝ)^i)
    F G (fun u => contribution A.toFinset B.toFinset (Nat.lcm M u.val.den) i o u)
    (s_pos i) (pow_pos hJ _) real_height_pos window_one
    (central_continuous A.toFinset B.toFinset N₄₄ (rho i))
    (nearby_grid C hi o hx hy hp) (nearby_replacement h hi o x y)
  rw [add_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (windowSum T₄₄ (s i) F) _).trans
    (add_le_add e₁ e₂)

end FiniteBorsuk.HeightArc
