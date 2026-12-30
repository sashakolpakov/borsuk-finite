import FiniteBorsuk.HeightReduction
import FiniteBorsuk.HeightEmpirical

/-! The actual two enlarged lists at the chosen scale and the support
and mass of their centered cubes. -/

noncomputable section
open PointCount Configuration SieveData Scales Selection MeasureTheory Set Metric
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

private theorem local_budget {a m j u t v : ℕ} (ha : a ≤ pow10 u) (hm : m ≤ pow10 j)
    (lo : 5+j+t+u ≤ v) : 10^5 * m * pow10 t * a ≤ pow10 v := by
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right (pow10 t)
    (Nat.mul_le_mul_left (10^5) hm)) ha) ?_
  unfold pow10
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) lo

theorem grid_budget {i : ℕ} (hi : i < 16) : 10^5 * M * T₄₄ * invS i ≤ N₄₄ :=
  local_budget (invS_upper hi) Paper.modulus_bound
    (by decide : 5+160000+680000+950000 ≤ 4000000)

private theorem tiny_ratio {m t k L N : ℕ} (hk : 0 < k) (hn : 0 < (N:ℝ))
    (h : 10^5 * m * t * k ≤ N) (hl : L ≤ m*t) :
    (L:ℝ)/N ≤ (k:ℝ)⁻¹/10^5 := by
  rw [mul_assoc (10^5) m] at h
  have le : 10^5 * L * k ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans h
  have hr : 10^5 * (L:ℝ) * k ≤ N := by exact_mod_cast le
  have ha : (0:ℝ) < k := Nat.cast_pos.mpr hk
  field_simp
  linarith only [hr]

theorem grid_tiny {i L : ℕ} (hi : i < 16) (hl : L ≤ M*T₄₄) :
    (L:ℝ)/N₄₄ ≤ (s i:ℝ)/10^5 :=
  tiny_ratio (invS_pos i) real_height_pos (grid_budget hi) hl

theorem mesh_tiny {i : ℕ} (hi : i < 16) :
    (M:ℝ)/N₄₄ ≤ (s i:ℝ)/10^5 :=
  grid_tiny hi (Nat.le_mul_of_pos_right _ window_one)

def nearby (C : List Vector9) (i : ℕ) (t : Tags (J^i)) (x : Space) :=
  localList C (tagOf i) keep (position N₄₄) (invS i) t x

variable {C : List Vector9} {i : ℕ} {t : Tags (J^i)} {x z : Space} {a : Vector9}

theorem mem_nearby :
    a ∈ nearby C i t x ↔
      a ∈ C ∧ trimmed M N₄₄ T₄₄ a ∧ tagOf i a = t ∧ dist x (position N₄₄ a) ≤ 1.005*s i := by
  simp only [nearby,localList,List.mem_filter,Bool.and_eq_true,kept_iff,
    decide_eq_true_eq,s,div_eq_mul_inv]

theorem nearby_sub (C : List Vector9) (i : ℕ) (t : Tags (J^i)) (x : Space) :
    (nearby C i t x).Sublist C := List.filter_sublist

theorem nearby_tag (h : C.Sublist Paper.A) (hi : i < 16) (ha : a ∈ nearby C i t x) :
    inClass i a t := by
  have hh := mem_nearby.mp ha
  exact hh.2.2.1 ▸ tag_spec hi.le (h.subset hh.1)

theorem cube_nearby {L : ℕ} (hi : i < 16) (hl : L ≤ M*T₄₄) (ha : a ∈ nearby C i t x)
    (hz : z ∈ centerCube L N₄₄ a) : z ∈ closedBall x (1.01*s i) := by
  have hd := center_distance L real_height_pos hz
  apply mem_closedBall.mpr
  refine (dist_triangle z (position N₄₄ a) x).trans ?_
  rw [dist_comm (position N₄₄ a)]
  linarith only [hd,(mem_nearby.mp ha).2.2.2,grid_tiny hi hl,s_pos i]

theorem local_volume (i : ℕ) (x : Space) :
    volume.real (closedBall x (1.01*s i)) ≤ 4*(s i:ℝ)^9 := by
  have hs := s_pos i
  rw [ball_volume x (by positivity),mul_pow,mul_comm (1.01^9:ℝ),mul_assoc,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left unit_ball_bounds.2 (by positivity : (0:ℝ) ≤ 1.01^9)).trans
    (by norm_num)

theorem nearby_mass (h : C.Sublist Paper.A) (hi : i < 16) (t : Tags (J^i)) (x : Space) :
    ((nearby C i t x).length:ℝ) * ((M:ℝ)/N₄₄)^9 / (((Paper.halfM/J^i)^7:ℕ):ℝ) ≤
      4*(s i:ℝ)^9 := by
  have nd := (nearby_sub C i t x).nodup (h.nodup Paper.nodup)
  rw [← List.toFinset_card_of_nodup nd]
  refine (band_mass_upper real_height_pos (fun o => Paper.prefix_count hi.le o (Prefix.digits t))
    (fun _ hx => nearby_tag h hi (List.mem_toFinset.mp hx)) (isCompact_closedBall _ _)
    ?_).trans (local_volume i x)
  exact fun _ ha _ hz => cube_nearby hi (Nat.le_mul_of_pos_right _ window_one)
    (List.mem_toFinset.mp ha) hz

end FiniteBorsuk.Height
