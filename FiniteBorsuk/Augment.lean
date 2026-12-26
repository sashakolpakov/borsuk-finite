module

public import FiniteBorsuk.AugmentGeometry
public import Quaternionic

/-!
# Adding dimensions to the two finite projector configurations

The real nine-vector hypothesis gives at least 46 + k parts in dimension 44 + k.
The quaternionic five-vector hypothesis gives at least 52 + k in that dimension.
Both finite list hypotheses are explicit.
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace
open FiniteBorsuk.Augment

namespace Finite44

private def uncentered (x : Vec) : Mat := WithLp.toLp 2 (outer x)

private def diagonal : Mat := WithLp.toLp 2 fun p => if p.1=p.2 then 1/9 else 0

private lemma inner_diagonal (A : Mat) :
    ⟪A,diagonal⟫ = (∑ i, A (i,i)) * (1/9) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [diagonal,mul_comm]
  · intro j _ h
    simp [diagonal,Ne.symm h]
  · simp

private lemma diagonal_norm_sq : ‖diagonal‖^2 = 1/9 := by
  rw [← real_inner_self_eq_norm_sq, inner_diagonal]
  norm_num [diagonal]

private lemma uncentered_norm_sq {x : Vec} (hx : x ≠ 0) : ‖uncentered x‖^2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = dot x x ^ 2 / (dot x x * dot x x) := by
      unfold dot
      conv_rhs => arg 1; rw [sq, Finset.sum_mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (x i * x j / dot x x)^2 = x i * x i * (x j * x j) / (dot x x * dot x x)
      rw [div_pow,sq (dot x x)]
      ring
    _ = _ := by rw [sq, div_self (mul_pos (dot_pos hx) (dot_pos hx)).ne']

theorem point_norm_sq {x : Vec} (hx : x ≠ 0) : ‖point x hx‖^2 = 8/9 := by
  have ht : ∑ i, uncentered x (i,i) = 1 := by
    change (∑ i, x i * x i / dot x x) = 1
    rw [← Finset.sum_div]
    exact div_self (dot_pos hx).ne'
  rw [point, embed.norm_map]
  change ‖uncentered x - diagonal‖^2 = 8/9
  rw [norm_sub_sq_real, uncentered_norm_sq hx, diagonal_norm_sq, inner_diagonal, ht]
  norm_num

variable {ι : Type*} [Fintype ι]

theorem augment_nat (k : ℕ) (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : 45 * independenceNumber v < Fintype.card ι) : Obstruction (44+k) (45+k) := by
  refine augment k (fun i => point (v i) (hv i)) (by decide) (8/9) (by norm_num)
    (fun i => point_norm_sq (hv i)) (fun i j => point_dist_le (hv i) (hv j)) ?_
  intro c
  obtain ⟨i,j,he,hz⟩ := monochromatic_pair h c
  exact ⟨i,j,he,point_dist_eq (hv i) (hv j) hz⟩

theorem augment_ratio [Nonempty ι] (k : ℕ) (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : (independenceNumber v : ℝ) / Fintype.card ι < 1/45) :
    Obstruction (44+k) (45+k) := by
  apply augment_nat k v hv
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_lt_div_iff₀ hp (by norm_num), one_mul, mul_comm] at h
  exact_mod_cast h

theorem augment_approximation
    (approximate : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → Vec,
      (∀ i, v i ≠ 0) ∧ (independenceNumber v : ℝ) / n <
        1 - 177 / (128 * Real.sqrt 2) + ε) (k : ℕ) : Obstruction (44+k) (45+k) := by
  obtain ⟨n,hn,v,hv,h⟩ := approximate _ (sub_pos.mpr cap_lt)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply augment_ratio k v hv
  rw [Fintype.card_fin]
  linarith only [h]

namespace Quaternionic
open scoped Quaternion

private lemma inner_center (A : Mat) :
    ⟪A,center⟫ = (∑ i, (A (i,i)).re) * (1/5) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · change ((A (i,i)) * star (center (i,i))).re = _
    have hc : center (i,i) = ((1/5 : ℝ) : ℍ) := by simp only [center, PiLp.toLp_apply, ite_true]
    rw [hc,Quaternion.star_coe,Quaternion.re_mul]
    simp only [Quaternion.re_coe,Quaternion.imI_coe,Quaternion.imJ_coe,Quaternion.imK_coe,
      mul_zero,sub_zero]
  · intro j _ h
    simp [center, Ne.symm h]
  · simp

private lemma center_norm_sq : ‖center‖^2 = 1/5 := by
  rw [← real_inner_self_eq_norm_sq, inner_center]
  simp only [center,PiLp.toLp_apply,ite_true,Quaternion.re_coe]
  norm_num

theorem point_norm_sq {x : Vec} (hx : x ≠ 0) : ‖point x hx‖^2 = 4/5 := by
  have ht : ∑ i, (proj x (i,i)).re = 1 := by
    have he := (projector_mem hx).2
    simp only [projector, PiLp.sub_apply, Quaternion.re_sub, Finset.sum_sub_distrib] at he
    simp only [center,PiLp.toLp_apply,ite_true,Quaternion.re_coe] at he
    norm_num at he
    linarith
  rw [point,embed.norm_map]
  change ‖proj x - center‖^2 = 4/5
  rw [norm_sub_sq_real, proj_norm_sq hx, center_norm_sq, inner_center, ht]
  norm_num

theorem augment_nat (k : ℕ) (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : 51 * independenceNumber v < Fintype.card ι) : Obstruction (44+k) (51+k) := by
  refine augment k (fun i => point (v i) (hv i)) (by decide) (4/5) (by norm_num)
    (fun i => point_norm_sq (hv i)) (fun i j => point_dist_le (hv i) (hv j)) ?_
  intro c
  obtain ⟨i,j,he,hz⟩ := monochromatic_pair h c
  exact ⟨i,j,he,point_dist_eq (hv i) (hv j) hz⟩

theorem augment_ratio [Nonempty ι] (k : ℕ) (v : ι → Vec) (hv : ∀ i, v i ≠ 0)
    (h : (independenceNumber v : ℝ) / Fintype.card ι < 1/51) :
    Obstruction (44+k) (51+k) := by
  apply augment_nat k v hv
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_lt_div_iff₀ hp (by norm_num), one_mul, mul_comm] at h
  exact_mod_cast h

theorem augment_approximation
    (approximate : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ v : Fin n → Vec,
      (∀ i, v i ≠ 0) ∧ (independenceNumber v : ℝ) / n <
        5/256 + ε) (k : ℕ) : Obstruction (44+k) (51+k) := by
  obtain ⟨n,hn,v,hv,h⟩ := approximate _ (sub_pos.mpr cap_lt)
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply augment_ratio k v hv
  rw [Fintype.card_fin]
  linarith only [h]

end Quaternionic
end Finite44
