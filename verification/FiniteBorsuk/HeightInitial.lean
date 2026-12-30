import FiniteBorsuk.HeightNormalization
import FiniteBorsuk.HeightTerminal

/-!
The two initial inequalities and the good-center lemma in Section 7.1
for the actual finite list of primitive vectors at the published height.
-/
noncomputable section
open PointCount Configuration SieveData Amplification
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

theorem sieve_member {x : Vector9} (h : x ∈ Paper.A) :
    permitted x ∧ position N₄₄ x ∈ shell := by
  obtain ⟨_,l,r,p⟩ := Sieve.mem_universe.mp h
  refine ⟨?_,position_shell height_pos l r⟩
  have four : 4 * (Paper.halfM : ℤ) = 2 * M := by
    rw [show (4 : ℤ) = 2 * 2 by decide,mul_assoc,Paper.prefix_double_int]
  unfold permitted Prefix.Allowed
  rw [four,Paper.prefix_double_int]
  exact p

theorem mesh_small : 2*((M:ℝ)/N₄₄) ≤ 1/100 :=
  mesh_budget.1.trans (by norm_num)

theorem population_mass :
    V - 500*(2*((M:ℝ)/N₄₄)) ≤ ((population N₄₄).card:ℝ) * unitMass := by
  rw [unitMass,← mul_div_assoc ((population N₄₄).card:ℝ)]
  exact full_mass_lower real_height_pos (Nat.pow_pos Paper.prefix_pos)
    mesh_small Paper.allowed_count (fun _ h hs => (mem_population height_pos).mpr ⟨h,hs⟩)

private theorem combine_mass {v d a b : ℝ} (hv : 3 ≤ v)
    (hd : d ≤ 1/10^12) (ha : v - 500*d ≤ a) (hb : a-b ≤ 1/10^10) :
    (1-1/10^9)*v ≤ b := by linarith

theorem sieve_mass : (1-1/10^9) * V ≤ (Paper.n:ℝ) * unitMass := by
  have h := removal_loss
  rw [sub_mul] at h
  exact combine_mass V_bounds.1 mesh_budget.1 population_mass h

theorem sieve_upper : (Paper.n:ℝ) * unitMass ≤ 4 := by
  have perm : ∀ x ∈ Paper.A.toFinset, permitted x :=
    fun _ hx => (sieve_member (List.mem_toFinset.mp hx)).1
  have up := full_mass_upper real_height_pos mesh_small Paper.allowed_count perm
    (fun _ hx => (sieve_member (List.mem_toFinset.mp hx)).2)
  rw [List.toFinset_card_of_nodup Paper.nodup,mul_div_assoc] at up
  refine up.trans ?_
  exact (add_le_add V_bounds.2
    (mul_le_mul_of_nonneg_left mesh_budget.1 (by norm_num : (0:ℝ) ≤ 500))).trans (by norm_num)

variable {C : List Vector9}

def trimmedSet (h : C.Sublist Paper.A) : TrimmedSet N₄₄ T₄₄ where
  points := C.toFinset.filter (trimmed M N₄₄ T₄₄)
  subset _ hx := h.subset (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
  safe _ hx := (Finset.mem_filter.mp hx).2
  positive := real_height_pos
  large := by exact_mod_cast window_one

theorem trimming (h : C.Sublist Paper.A) :
    ((C.length:ℝ) - (trimmedSet h).points.card) * unitMass ≤ 500/10^12 := by
  have small := mesh_budget.2.trans (by norm_num : (1:ℝ)/10^12 ≤ 1/100)
  have mem : ∀ x ∈ C.toFinset, x ∈ Paper.A := fun _ hx =>
    h.subset (List.mem_toFinset.mp hx)
  have t := trim_loss (S := C.toFinset) real_height_pos (by exact_mod_cast window_one)
    small Paper.allowed_count (fun x hx => (sieve_member (mem x hx)).1)
    (fun x hx => (sieve_member (mem x hx)).2)
  rw [List.toFinset_card_of_nodup (h.nodup Paper.nodup),mul_div_assoc] at t
  apply le_trans t
  exact (mul_le_mul_of_nonneg_left mesh_budget.2 (by norm_num : (0:ℝ) ≤ 500)).trans_eq (by ring)

private theorem combine_trim {v d a b c : ℝ} (hv : 3 ≤ v) (hd : 0 < d)
    (ha : (1-1/10^9) * v ≤ a*d) (hb : 9999955*a ≤ 450000000*b)
    (hc : (b-c)*d ≤ 500/10^12) :
    1/45 - 2/10000000 ≤ c*d/v := by
  rw [le_div_iff₀ (by linarith : 0 < v)]
  linarith only [hv,ha,hc,mul_le_mul_of_nonneg_right hb hd.le]

def empirical (h : C.Sublist Paper.A) := layers (trimmedSet h).table

theorem initial_mass (h : C.Sublist Paper.A) (large : cutoff Paper.n ≤ C.length) :
    1/45 - 2/10000000 ≤ (empirical h).F 16 := by
  rw [empirical,TrimmedSet.final_mass,mul_div_assoc,← Nat.cast_pow]
  exact combine_trim V_bounds.1 unit_pos sieve_mass
    (by exact_mod_cast (cutoff_iff _ _).mp large) (trimming h)

/-- A large sublist of the published sieve always has a good scale. -/
theorem centers (h : C.Sublist Paper.A) (large : cutoff Paper.n ≤ C.length) :
    ∃ i < 16, alpha + 2 / 10000000 < (empirical h).G i :=
  (empirical h).good_scale (initial_mass h large)

end FiniteBorsuk.Height
