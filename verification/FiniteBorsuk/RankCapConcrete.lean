import FiniteBorsuk.RankCapRigidity

/-!
# Explicit forms for the complex and quaternionic scalar fields

The sets are on the unit sphere. For a measurable family of right
lines, take its full inverse image on the sphere. The uniform line
and perpendicular-pair laws are the images of angular and incidence.
-/

noncomputable section
open MeasureTheory
open scoped Quaternion
namespace FiniteBorsuk.RankCap

variable {n : ℕ} [NeZero n] [Fact (3 ≤ n)]

theorem complex_tail (t : ℝ) :
    (params ℂ n).B t = (1-t)^(n-1) := by
  have hn : 3 ≤ n := Fact.out
  have hu : (params ℂ n).u = 0 := by simp [params, Complex.finrank_real_complex]
  have hv : (params ℂ n).v + 1 = n-1 := by
    simp only [params, Complex.finrank_real_complex]; omega
  rw [Beta.B,hu,hv]; simp

theorem quaternion_tail (t : ℝ) :
    (params ℍ n).B t = (1-t)^(2*(n-1)) * (1+(2*((n:ℝ)-1))*t) := by
  have hn : 3 ≤ n := Fact.out
  have h4 : Module.finrank ℝ ℍ = 4 := Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans
    finrank_euclideanSpace_fin
  have hm := params_left ℍ n
  have hu : (params ℍ n).u = 1 := by
    rw [h4] at hm; omega
  have hv : (params ℍ n).v + 1 = 2*(n-1) := by
    have hr := params_right ℍ n
    rw [h4] at hr; omega
  have he : (((params ℍ n).v:ℝ) + 1) = 2*((n:ℝ)-1) := by
    rw [← Nat.cast_add_one, hv,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega),Nat.cast_one]
  rw [Beta.B,hu,hv,he,Nat.cast_one,one_mul]

/-- Complex rank-one cap bound with rigidity. -/
theorem complex_single (a b : U ℂ n) (hab : H a.val b.val = 0)
    (A : Set (U ℂ n)) (hA : MeasurableSet A) (hz : incidence a b (A ×ˢ A) = 0) :
    (angular ℂ n).real A ≤ (1/2:ℝ)^(n-1) ∧
    ((angular ℂ n).real A = (1/2:ℝ)^(n-1) →
      ∃ e : U ℂ n, A =ᵐ[angular ℂ n] {x | 1/2 < ‖H e.val x.val‖^2}) := by
  simpa only [complex_tail,show (1:ℝ)-1/2 = 1/2 by norm_num]
    using single a b hab A hA hz

namespace QuaternionCap

scoped instance : MeasurableSpace ℍ := borel _
scoped instance : BorelSpace ℍ := ⟨rfl⟩

/-- Quaternionic rank-one cap bound with rigidity. -/
theorem quaternion_single (a b : U ℍ n) (hab : H a.val b.val = 0)
    (A : Set (U ℍ n)) (hA : MeasurableSet A) (hz : incidence a b (A ×ˢ A) = 0) :
    (angular ℍ n).real A ≤ (1/2:ℝ)^(2*(n-1)) * n ∧
    ((angular ℍ n).real A = (1/2:ℝ)^(2*(n-1)) * n →
      ∃ e : U ℍ n, A =ᵐ[angular ℍ n] {x | 1/2 < ‖H e.val x.val‖^2}) := by
  simpa only [quaternion_tail,show (1:ℝ)-1/2 = 1/2 by norm_num,
    show (1:ℝ)+2*((n:ℝ)-1)*(1/2) = n by ring] using single a b hab A hA hz

end QuaternionCap
end FiniteBorsuk.RankCap
