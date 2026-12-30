import FiniteBorsuk.HeightBundle
import FiniteBorsuk.HeightExtra
import FiniteBorsuk.HeightBlocks

/-! Contraction on any two child classes with the same prefix length,
by disintegrating over the old sites in the original modulus. -/
noncomputable section
open PointCount SieveData Configuration Set
open scoped Classical
namespace FiniteBorsuk.Height
open HeightArc
attribute [local instance] Sieve.vectorEq

variable {e j : ℕ} [NeZero e]

def supplement (e : ℕ) [NeZero e] (a b : Vector9) :=
  extraKernel (e := e) (residue a) (residue b)

theorem split_extra (cop : e.Coprime M) (hj : j ≤ 16) (t w : Tags (J^j)) (f g : Vector9 → ℝ) :
    cross (sites (M*e) j t) (sites (M*e) j w) (supplement e) f g =
      ∑ a ∈ sites M j t, ∑ b ∈ sites M j w, cross Finset.univ Finset.univ extraKernel
        (fun u => f (splice cop a u)) (fun v => g (splice cop b v)) := by
  unfold cross
  rw [splice_sum cop hj]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [splice_sum cop hj]
  simp only [supplement,splice_new]

theorem new_card (cop : e.Coprime M) (hj : j ≤ 16) (t : Tags (J^j)) :
    (sites (M*e) j t).card = (sites M j t).card * e^9 := by
  have eq := splice_sum cop hj t (fun _ => (1:ℕ))
  simpa [Extra,ZMod.card] using eq

theorem extra_cross (cop : e.Coprime M) (hj : j ≤ 16) (t w : Tags (J^j))
    (f g : Vector9 → ℝ) (hf : ∀ a, f a ∈ Icc (0:ℝ) 1) (hg : ∀ b, g b ∈ Icc (0:ℝ) 1) :
    (e:ℝ)^7 * ‖cross (sites (M*e) j t) (sites (M*e) j w) (supplement e) f g‖^2 ≤
      ((sites (M*e) j t).card:ℝ)^2 * (∑ a ∈ sites (M*e) j t, f a) *
        ∑ b ∈ sites (M*e) j w, g b := by
  rw [split_extra cop hj,splice_sum cop hj t f,splice_sum cop hj w g,new_card cop hj]
  refine le_trans (extra_bundle (sites M j t) (sites M j w)
    (fun a u => f (splice cop a u)) (fun b v => g (splice cop b v))
    (fun _ _ => hf _) (fun _ _ => hg _)) ?_
  rw [sites_same hj Paper.prefix_modulus_pos (dvd_refl _) w t,
    Nat.cast_mul,Nat.cast_pow,mul_pow,sq ((sites M j t).card:ℝ)]

end FiniteBorsuk.Height
