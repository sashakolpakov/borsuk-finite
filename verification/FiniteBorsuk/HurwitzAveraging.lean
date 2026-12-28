module

public import FiniteBorsuk.HurwitzFrame
public import Quaternionic

/-!
# Haar averaging against an arbitrary finite quaternionic family

Normalize each nonzero vector and rotate the whole family by one Haar
sample. The indices landing in a fixed independent set form an independent
subfamily for every rotation. The expected count is the angular mass
times the size of the family. Repeated vectors cause no difficulty.
-/

@[expose] public noncomputable section
open MeasureTheory Filter WithLp
open Finite44.Quaternionic
open scoped Classical Quaternion

namespace FiniteBorsuk.Hurwitz.Lattice

private def assemble (v : Vec) : E := toLp 2 fun i : Axis => Arc.e (v i.1) i.2

private theorem block_assemble (v : Vec) : block (assemble v) = v := by
  funext i
  unfold block
  refine (congrArg Arc.e.symm ?_).trans (Arc.e.symm_apply_apply _)
  ext k
  rfl

private theorem assemble_ne_zero (v : Vec) (hv : v ≠ 0) : assemble v ≠ 0 := by
  intro h
  apply hv
  rw [← block_assemble v,h]
  funext i
  exact (map_eq_zero_iff _ Arc.e.symm.injective).mpr (by ext; rfl)

private def direction (v : Vec) (hv : v ≠ 0) : S :=
  ⟨‖assemble v‖⁻¹ • assemble v,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (assemble_ne_zero v hv))]⟩

private theorem block_direction (v : Vec) (hv : v ≠ 0) :
    block (direction v hv) = ‖assemble v‖⁻¹ • v := by
  funext i
  change block (‖assemble v‖⁻¹ • assemble v) i = _
  rw [block_smul,block_assemble]
  rfl

private theorem direction_orthogonal {x y : Vec} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : form x y = 0) : Frame.H (direction x hx) (direction y hy) = 0 := by
  change Chart.form x y = 0 at hxy
  rw [Frame.H,block_direction,block_direction,form_smul_left,form_smul_right,hxy,
    smul_zero,smul_zero]

/-- The angular mass is bounded by the independence ratio of every
nonempty finite family, with arbitrary indexing and multiplicities. -/
theorem measurable_le_ratio {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → Vec)
    (hv : ∀ i, v i ≠ 0) (K : Set S) (hK : MeasurableSet K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, Frame.H x y ≠ 0) :
    angular.real K ≤ (independenceNumber v : ℝ) / Fintype.card ι := by
  let x (i : ι) := direction (v i) (hv i)
  let T (i : ι) := (fun g => Frame.act g (x i)) ⁻¹' K
  have hT (i : ι) : MeasurableSet (T i) := hK.preimage (Frame.orbit_measurable _)
  let F (i : ι) : Frame.symplectic → ℝ := (T i).indicator 1
  have hint (i : ι) (_ : i ∈ Finset.univ) : Integrable (F i) Frame.law :=
    (integrable_const (1 : ℝ)).indicator (hT i)
  have hm (i : ι) : (∫ g, F i g ∂Frame.law) = angular.real K :=
    (integral_indicator_one (hT i)).trans
      ((Frame.orbit_preserving (x i)).measureReal_preimage hK.nullMeasurableSet)
  have bound (g : Frame.symplectic) : ∑ i, F i g ≤ (independenceNumber v : ℝ) := by
    let I := Finset.univ.filter fun i => g ∈ T i
    have hind : Independent v I := by
      intro i h₁ j h₂ _ he
      have h : Frame.H (Frame.act g (x i)) (Frame.act g (x j)) = 0 :=
        (Frame.act_H _ _ _).trans (direction_orthogonal (hv i) (hv j) he)
      exact hi _ (Finset.mem_filter.mp h₁).2 _ (Finset.mem_filter.mp h₂).2 h
    have he : (∑ i, F i g) = (I.card : ℝ) := by
      simp only [F,Set.indicator_apply,Pi.one_apply,← Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul,mul_one,I]
    rw [he]
    exact_mod_cast card_le_independenceNumber hind
  have h := integral_mono (integrable_finsetSum _ hint)
    (integrable_const (independenceNumber v : ℝ)) bound
  rw [integral_finsetSum _ hint] at h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card ι),mul_comm]
  simpa only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,integral_const,
    probReal_univ,one_smul] using h

theorem compact_le_ratio {n : ℕ} (v : Fin (n+1) → Vec)
    (hv : ∀ i, v i ≠ 0) (K : Set S) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ y ∈ K, Frame.H x y ≠ 0) :
    angular.real K ≤ (independenceNumber v : ℝ) / (n+1 : ℕ) := by
  simpa only [Fintype.card_fin] using measurable_le_ratio v hv K hK.measurableSet hi

end FiniteBorsuk.Hurwitz.Lattice
