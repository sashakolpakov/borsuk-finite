import FiniteBorsuk.HeightQuadratic
import FiniteBorsuk.HeightArcOutside

/-!
Cauchy–Schwarz over the old residues, after applying the stronger
nine-coordinate estimate to the new residues.
-/
noncomputable section
open Set PointCount Configuration
open scoped Classical
namespace FiniteBorsuk.Height
open HeightArc

theorem sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ u ∈ S, f u‖^2 ≤ S.card * ∑ u ∈ S, ‖f u‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun u => ‖f u‖)

theorem bundle {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (z : ι → κ → ℂ) (f : ι → ℝ) (g : κ → ℝ) {d c : ℝ} (hd : 0 ≤ d)
    (h : ∀ a b, d * ‖z a b‖^2 ≤ c^2 * f a * g b) :
    d * ‖∑ a ∈ S, ∑ b ∈ T, z a b‖^2 ≤
      (S.card:ℝ) * T.card * c^2 * (∑ a ∈ S, f a) * ∑ b ∈ T, g b := by
  have e : d * (∑ a ∈ S, ∑ b ∈ T, ‖z a b‖^2) ≤ c^2 * (∑ a ∈ S, f a) * ∑ b ∈ T, g b := by
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => lhs; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => h a b
  have h₁ := sum_sq S fun a => ∑ b ∈ T, z a b
  have h₂ := Finset.sum_le_sum (s := S) fun a _ => sum_sq T (z a)
  rw [← Finset.mul_sum] at h₂
  refine (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))) hd).trans ?_
  rw [← mul_assoc (S.card:ℝ),mul_left_comm d]
  exact (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ S.card * (T.card:ℝ))).trans_eq
    (by ring)

variable {e : ℕ} [NeZero e]

theorem extra_operator : operator Finset.univ Finset.univ (@extraKernel e _)
    ((e:ℝ)^7) ((e:ℝ)^9) := by
  intro f
  refine (mul_le_mul_of_nonneg_left (outside_l2 f) (by positivity : (0:ℝ) ≤ e^7)).trans_eq ?_
  ring

theorem extra_bundle {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (f : ι → Extra e → ℝ) (g : κ → Extra e → ℝ)
    (hf : ∀ a u, f a u ∈ Icc (0:ℝ) 1) (hg : ∀ b v, g b v ∈ Icc (0:ℝ) 1) :
    (e:ℝ)^7 * ‖∑ a ∈ S, ∑ b ∈ T,
      cross Finset.univ Finset.univ extraKernel (f a) (g b)‖^2 ≤
    (S.card:ℝ) * T.card * ((e:ℝ)^9)^2 *
      (∑ a ∈ S, ∑ u, f a u) * ∑ b ∈ T, ∑ v, g b v :=
  bundle S T _ _ _ (by positivity) (fun a b =>
    cross_sq (by positivity) extra_operator (hf a) (hg b))

end FiniteBorsuk.Height
