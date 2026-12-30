import PointCount.Analysis
import FiniteBorsuk.HeightArcCharacters

/-!
Fourier extraction for the two (possibly overlapping) actual lists
in Section 7.3. No support-disjointness assumption is needed. The
annulus excludes the origin, so the constant Fourier coefficient
counts exactly the ordered rectangle from the finite reduction.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open MeasureTheory Configuration PointCount RealTransfer.Arc
open scoped Classical
attribute [local instance] Sieve.vectorEq

theorem dot_sum (x y : Vector9) : dot x y = ∑ i, x i * y i := by
  rw [dot, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem dot_self_ne {x : Vector9} (hx : x ≠ fun _ => 0) : dot x x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  rw [dot_sum]
  exact ne_of_gt (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩)

theorem wave_norm (n : ℤ) (θ : ℝ) : ‖Sampling.wave n θ‖ = 1 := by
  rw [Sampling.wave,fourier_apply]
  exact Circle.norm_coe _

theorem wave_integral (k : ℤ) :
    (∫ θ in Set.Ico (0 : ℝ) 1, Sampling.wave k θ) = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [Sampling.wave, one_div, inv_one, one_smul, zero_add, neg_zero,
    fourier_zero, Pi.single_apply, eq_comm (a := (0:ℤ))] using h

def localSum (A B : Finset Vector9) (θ : ℝ) : ℂ :=
  ∑ x ∈ A, ∑ y ∈ B, Sampling.wave (dot x y) θ

theorem continuous_localSum (A B : Finset Vector9) : Continuous (localSum A B) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => Sampling.wave_continuous _

theorem periodic_localSum (A B : Finset Vector9) : Function.Periodic (localSum A B) 1 := by
  intro θ
  simp only [localSum, Sampling.wave, AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem term_integrable (k : ℤ) :
    Integrable (Sampling.wave k) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (Sampling.wave_continuous k).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem integral_finset (A B : Finset Vector9) :
    (∫ θ in Set.Ico (0 : ℝ) 1, localSum A B θ) =
      ∑ x ∈ A, ∑ y ∈ B, if dot x y = 0 then (1:ℂ) else 0 := by
  unfold localSum
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => term_integrable (dot x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ fun y _ => term_integrable (dot x y)]
  exact Finset.sum_congr rfl fun y _ => wave_integral (dot x y)

private theorem row_integral {x : Vector9} (hx : x ≠ fun _ => 0)
    (B : List Vector9) (hB : B.Nodup) :
    (∑ y ∈ B.toFinset, if dot x y = 0 then (1:ℂ) else 0) =
      ((B.filter (Records.orth id x)).length : ℂ) := by
  rw [List.sum_toFinset _ hB]
  clear hB
  induction B with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : dot x y = 0
    · have ne : x ≠ y := by rintro rfl; exact dot_self_ne hx h
      simp [Records.orth,h,ne,add_comm]
    · simp [Records.orth,h]

theorem integral_rectangle {A B : List Vector9} (hA : A.Nodup) (hB : B.Nodup)
    (hx : ∀ x ∈ A, x ≠ fun _ => 0) :
    (∫ θ in Set.Ico (0 : ℝ) 1, localSum A.toFinset B.toFinset θ) =
      (rectangle (Records.orth id) A B : ℂ) := by
  rw [integral_finset,rectangle, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hA]
  exact Finset.sum_congr rfl fun x h => row_integral (hx x (List.mem_toFinset.mp h)) B hB

theorem integral_actual {A B : List Vector9} (hA : A.Sublist Paper.A) (hB : B.Sublist Paper.A) :
    (∫ θ in Set.Ico (0 : ℝ) 1, localSum A.toFinset B.toFinset θ) =
      (rectangle (Records.orth id) A B : ℂ) :=
  integral_rectangle (Paper.nodup.sublist hA) (Paper.nodup.sublist hB)
    (fun _ hx => Paper.nonzero _ (hA.subset hx))

/-- Exact dissection for the integer count. D is the Dirichlet
coverage parameter, independent of the size of the list. -/
theorem rectangle_dissection {A B : List Vector9} (hA : A.Sublist Paper.A)
    (hB : B.Sublist Paper.A) {D : ℕ} (hD : 0 < D) :
    HasSum (fun r : Center => ∫ t : ℝ, mask D r.val t •
      localSum A.toFinset B.toFinset (point D r.val t))
      ((D:ℝ)^2 • (rectangle (Records.orth id) A B : ℂ)) := by
  rw [← integral_actual hA hB]
  exact hasSum_dissection hD (periodic_localSum _ _)
    (fun _ _ => (continuous_localSum _ _).integrableOn_Icc)

end FiniteBorsuk.HeightArc
