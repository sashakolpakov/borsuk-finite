module

public import FiniteBorsuk.MatrixHeatMatrix
public import FiniteBorsuk.MatrixHeatNet
public import FiniteBorsuk.MatrixHeatTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A compact set of well-conditioned Gaussian matrices

A finite net tests the directions of the transpose of a matrix.
The two exponential bounds control the exceptional matrices for each
test. The estimates below apply once there are at least 256 columns
per row and give full row rank throughout the compact set.
-/

@[expose] public noncomputable section

open MeasureTheory Real Matrix WithLp Set

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ}

def RowLower (x : Mat k ℓ) : Prop :=
  ∀ u : Fin k → ℝ, (ℓ:ℝ)/4 * (∑ i, u i ^ 2) ≤ ∑ a, (∑ i, u i * x i a)^2

def rowDomain (k ℓ : ℕ) : Set (Mat k ℓ) := {x | RowBound x ∧ RowLower x}

theorem RowLower.independent {x : Mat k ℓ} (hx : RowLower x) (hℓ : 0 < ℓ) :
    LinearIndependent ℝ x.row := by
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  have hz (a : Fin ℓ) : (∑ j, u j * x j a) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,Pi.zero_apply]
      using congrFun hu a
  have hb := hx u
  simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero] at hb
  by_contra h
  have hp : 0 < ∑ j, u j ^ 2 := Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero h⟩
  exact hb.not_gt (by positivity)

theorem RowLower.rank {x : Mat k ℓ} (hx : RowLower x) (hℓ : 0 < ℓ) : x.rank = k := by
  simpa only [Fintype.card_fin] using (hx.independent hℓ).rank_matrix

private lemma entry_bound {x : Mat k ℓ} (hx : RowBound x) (i : Fin k) (a : Fin ℓ) :
    (x i a)^2 ≤ 2 * (ℓ:ℝ) := by
  have he := hx (fun j => if j = i then 1 else 0)
  simp [ite_mul,ite_pow] at he
  exact (Finset.single_le_sum (f := fun b => x i b ^ 2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans he

theorem compact_rowDomain (k ℓ : ℕ) : IsCompact (rowDomain k ℓ) := by
  have hc (u : Fin k → ℝ) :
      Continuous (fun x : Mat k ℓ => ∑ a, (∑ i, u i * x i a)^2) :=
    continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_id.matrix_elem i a)).pow 2
  have hclosed : IsClosed (rowDomain k ℓ) := by
    have hu : IsClosed {x : Mat k ℓ | RowBound x} := by
      simp only [RowBound,Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_le (hc u) continuous_const
    have hl : IsClosed {x : Mat k ℓ | RowLower x} := by
      simp only [RowLower,Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_le continuous_const (hc u)
    exact hu.inter hl
  let c := √(2 * (ℓ:ℝ))
  refine (isCompact_Icc (a := -c) (b := c)).matrix.of_isClosed_subset hclosed ?_
  intro x hx i a
  have ht : |x i a| ≤ c :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact entry_bound hx.1 i a)
  exact abs_le.mp ht

private def rowMap (x : Mat k ℓ) : Space k →L[ℝ] Space ℓ :=
  (Matrix.toEuclideanLin xᵀ).toContinuousLinearMap

private lemma rowMap_sq (x : Mat k ℓ) (u : Space k) :
    ‖rowMap x u‖^2 = energy u x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ a, (∑ i, x i a * u i)^2) = _
  simp only [energy,rowVec,mul_comm]

private theorem domain_of_net (s : Finset (Space k))
    (hs : ∀ u : Space k, ‖u‖ = 1 → ∃ v ∈ s, dist u v ≤ 1/8)
    (x : Mat k ℓ) (hw : ∀ v ∈ s, (ℓ:ℝ)/2 ≤ energy v x ∧ energy v x ≤ 3 * (ℓ:ℝ)/2) :
    x ∈ rowDomain k ℓ := by
  let L := rowMap x
  have hL : ‖L‖ ^ 2 ≤ 2 * (ℓ:ℝ) :=
    norm_sq_of_net s hs L (fun v hv => (rowMap_sq x v).trans_le (hw v hv).2)
  have hmin (u : Space k) (hu : ‖u‖ = 1) : (ℓ:ℝ)/4 ≤ ‖L u‖^2 := by
    obtain ⟨v,hv,hd⟩ := hs u hu
    have hlow : (ℓ:ℝ)/2 ≤ ‖L v‖^2 := (hw v hv).1.trans_eq (rowMap_sq x v).symm
    have hm : ‖L‖ ≤ 2 * ‖L v‖ :=
      le_of_sq_le_sq (by rw [mul_pow]; linarith) (by positivity)
    rw [dist_comm,dist_eq_norm] at hd
    have ht := (L.le_opNorm (v-u)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    rw [map_sub] at ht
    have hn : 3/4 * ‖L v‖ ≤ ‖L u‖ := by linarith [norm_sub_norm_le (L v) (L u)]
    have hsq := pow_le_pow_left₀ (by positivity) hn 2
    rw [mul_pow] at hsq
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hlo (u : Space k) : (ℓ:ℝ)/4 * ‖u‖^2 ≤ ‖L u‖^2 := by
    by_cases h : u = 0
    · simp [h]
    have hp : 0 < ‖u‖ := norm_pos_iff.mpr h
    have ht := hmin (‖u‖⁻¹ • u)
      (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne'])
    rw [map_smul,norm_smul,norm_inv,norm_norm,mul_pow,inv_pow,← div_eq_inv_mul] at ht
    exact (le_div_iff₀ (by positivity)).mp ht
  constructor
  · intro u
    let v : Space k := toLp 2 u
    have ht := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
    rw [mul_pow] at ht
    have he := ht.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
    rw [show L = rowMap x by rfl,rowMap_sq,EuclideanSpace.real_norm_sq_eq] at he
    exact he
  · intro u
    have ht := hlo (toLp 2 u)
    rw [show L = rowMap x by rfl,rowMap_sq,EuclideanSpace.real_norm_sq_eq] at ht
    exact ht

private theorem total_tail (hk : 0 < k) (hℓ : 256 * k ≤ ℓ) :
    (17:ℝ)^k * (exp (-(ℓ:ℝ)/40) + exp (-(ℓ:ℝ)/40)) ≤ 1/2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have hl' : 256 * (k:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : (17:ℝ)^k ≤ ((2:ℝ)^5)^k := by gcongr; norm_num
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← pow_mul,← two_mul, ← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,one_div,← Real.exp_neg,exp_le_exp]
  push_cast
  linarith [log_two_lt_d9, mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) k)]

theorem rowDomain_mass (k ℓ : ℕ) (hk : 0 < k) (hℓ : 256 * k ≤ ℓ) :
    1/2 ≤ (standard k ℓ).real (rowDomain k ℓ) := by
  obtain ⟨s,hcard,hunit,hcov⟩ := unit_net k
  let bad := fun u : Space k =>
    {x : Mat k ℓ | energy u x < (ℓ:ℝ)/2} ∪ {x | 3 * (ℓ:ℝ)/2 < energy u x}
  have hin : (rowDomain k ℓ)ᶜ ⊆ ⋃ u ∈ s, bad u := by
    intro x hx
    by_contra hn
    apply hx
    apply domain_of_net s hcov
    intro v hv
    have hb : x ∉ bad v := fun h => hn (mem_iUnion₂.mpr ⟨v,hv,h⟩)
    exact ⟨not_lt.mp (fun h => hb (Or.inl h)),not_lt.mp (fun h => hb (Or.inr h))⟩
  have ht : (standard k ℓ).real (rowDomain k ℓ)ᶜ ≤ 1/2 := by
    refine (measureReal_mono hin (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s bad).trans ?_)
    refine (Finset.sum_le_sum (fun v hv => (measureReal_union_le (μ := standard k ℓ) {x | energy v x < (ℓ:ℝ)/2}
      {x | 3 * (ℓ:ℝ)/2 < energy v x}).trans
      (add_le_add (energy_lower_tail v (hunit v hv)) (energy_upper_tail v (hunit v hv))))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hs : (s.card:ℝ) ≤ (17:ℝ)^k := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (total_tail hk hℓ)
  rw [probReal_compl_eq_one_sub (compact_rowDomain k ℓ).measurableSet] at ht
  linarith

theorem exists_rowBound (k ℓ : ℕ) (hk : 0 < k) (hℓ : 256 * k ≤ ℓ) :
    ∃ K : Set (Mat k ℓ), MeasurableSet K ∧ 1/2 ≤ (standard k ℓ).real K ∧
      ∀ x ∈ K, RowBound x :=
  ⟨rowDomain k ℓ,(compact_rowDomain k ℓ).measurableSet,
    rowDomain_mass k ℓ hk hℓ,fun _ hx => hx.1⟩

end FiniteBorsuk.MatrixModel.Gauss
