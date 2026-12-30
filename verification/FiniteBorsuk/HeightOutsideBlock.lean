import FiniteBorsuk.HeightPrincipalGroup
import FiniteBorsuk.HeightWeighted
import FiniteBorsuk.HeightSupplement
import FiniteBorsuk.HeightKernelNorm

/-!
At fixed outside factor e, the old kernel is constant on each child
rectangle. Only the supplementary nine-coordinate kernel is oscillatory.
-/
noncomputable section
open Configuration PointCount SieveData Scales
open scoped Classical
namespace FiniteBorsuk.Height
open HeightArc
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

variable {i e : ℕ}

theorem principal_dvd (hi : i < 16) : (J^i)^2*J ∣ M :=
  modulus.symm ▸ (Scales.prefix_nested J hi).2.2

variable [NeZero e] {t : Tags (J^i)} {u v : Tags J}

theorem outside_digit (hi : i < 16) (cop : e.Coprime M) {a b : Vector9}
    (ha : inClass (i+1) a (extend J i (t,u)))
    (hb : inClass (i+1) b (extend J i (t,v))) :
    (∑ r ∈ outside ((J^i)^2*J) e, Sampling.wave (dot a b) (r.val:ℝ)) =
      ((J:ℂ)^i)^2 * (kernel u v : ℂ) * supplement e a b := by
  have d := principal_dvd hi
  have pos := Nat.pos_of_dvd_of_pos d Paper.prefix_modulus_pos
  rw [outside_sum pos (NeZero.pos e) (cop.symm.coprime_dvd_left d),← complete_sum pos,
    digit_character hi ha hb,supplement,extraKernel_eq]

def outsideValue (A B : Finset Vector9) (e : ℕ) [NeZero e] (i : ℕ) (t : Tags (J^i))
    (u v : Tags J) :=
  averagedKernel A B (M*e) (i+1) (extend J i (t,u)) (extend J i (t,v)) (supplement e)

theorem outside_block (A B : Finset Vector9) (hi : i < 16)
    (cop : e.Coprime M) (t : Tags (J^i)) (u v : Tags J) :
    characterBlock A B (M*e) i t (outside ((J^i)^2*J) e) u v =
      ((J:ℂ)^i)^2 * (kernel u v : ℂ) * outsideValue A B e i t u v := by
  rw [characterBlock,outsideValue,averagedKernel,rawKernel,← mul_div_assoc,Finset.mul_sum]
  refine congrArg₂ (fun a b : ℂ => a / b) ?_ rfl
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [outside_digit (t := t) (u := u) (v := v) hi cop
    (mem_permitted.mp ha).2 (mem_permitted.mp hb).2,mul_assoc _ (supplement e a b)]

theorem outside_group (A B : Finset Vector9) (hi : i < 16)
    (cop : e.Coprime M) (t : Tags (J^i)) :
    (∑ r ∈ outside ((J^i)^2*J) e, contribution A B (M*e) i t r) =
      ((J:ℂ)^i)^2 * digitLaw.complexTotal (outsideValue A B e i t) := by
  have pos := Nat.mul_pos Paper.prefix_modulus_pos (NeZero.pos e)
  rw [group_average A B hi pos (dvd_mul_right _ _),← Coupling.complex_scale]
  exact congrArg₂ (fun a b : ℂ => a / b) (Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => outside_block A B hi cop t u v) rfl

theorem outside_sq {A B : Finset Vector9} {x y : Space} (hi : i < 16)
    (hx : x ∈ core (r i)) (hy : y ∈ core (r i)) (cop : e.Coprime M)
    (ha : Supported A (M*e) i x) (hb : Supported B (M*e) i y) (t : Tags (J^i)) :
    (e:ℝ)^7 * ‖digitLaw.complexTotal (outsideValue A B e i t)‖^2 ≤
      lambda * (80*(s i:ℝ)^17 * mainTerm A B (M*e) i t) := by
  have pos := Nat.mul_pos Paper.prefix_modulus_pos (NeZero.pos e)
  apply digitLaw.complex_sq _ (fun u v =>
    pairMass incidence (childMean A (M*e) i t u) (childMean B (M*e) i t v))
    (b := 80*(s i:ℝ)^17) (by positivity)
  intro u v
  exact mean_kernel_sq pos (dvd_mul_right _ _) (j := i+1) hi hx hy ha hb (by positivity)
    (extend J i (t,u)) (extend J i (t,v)) (supplement e) (extra_cross cop hi _ _)

end FiniteBorsuk.Height
