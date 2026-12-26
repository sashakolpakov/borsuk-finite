module

public import FiniteBorsuk.MatrixResidue
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite character inversion for the matrix equations

The rational frequencies whose denominators divide a fixed modulus
are enumerated without repetition by residue vectors. Counting measure
on this part of the spectrum introduces no normalization. Summing the
characters gives the modulus to the number of equations on the common
zero set and vanishes elsewhere.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical

namespace FiniteBorsuk.MatrixModel.Characters

variable {h : ℕ}

/-- The frequency represented coordinatewise by the standard integer lifts divided by n. -/
def embed (n : ℕ) [NeZero n] : (Fin h → ZMod n) ↪ Frequency h where
  toFun a i := ⟨(a i).val / (n : ℚ), by positivity,
    (div_lt_one (show 0 < (n : ℚ) by exact_mod_cast NeZero.pos n)).mpr
      (by exact_mod_cast (a i).val_lt)⟩
  inj' := by
    intro a b he
    funext i
    apply ZMod.val_injective n
    have ht : ((a i).val : ℚ) / n = (b i).val / (n : ℚ) :=
      congrArg Subtype.val (congrFun he i)
    exact_mod_cast (div_left_inj' (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne n))).mp ht

theorem range_embed (n : ℕ) [NeZero n] :
    Set.range (embed (h := h) n) = {θ : Frequency h | ∀ i, (θ i).val.den ∣ n} := by
  ext θ
  constructor
  · rintro ⟨a,rfl⟩ i
    have he : (embed n a i).val = Rat.divInt (a i).val n := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
      rfl
    rw [he, ← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _
  · intro hθ
    choose a ha using fun i => exists_digit (θ i) (hθ i) (NeZero.pos n)
    refine ⟨fun i => (a i).val, ?_⟩
    funext i
    apply Subtype.ext
    change (((a i).val : ZMod n).val : ℚ) / n = (θ i).val
    rw [ZMod.val_natCast_of_lt (a i).isLt, div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)), ha]

theorem commonDen_embed_dvd (n : ℕ) [NeZero n] (a : Fin h → ZMod n) :
    commonDen (embed n a) ∣ n := by
  have he : embed n a ∈ Set.range (embed n) := ⟨a,rfl⟩
  rw [range_embed] at he
  exact Finset.lcm_dvd fun i _ => he i

theorem wave_embed (n : ℕ) [NeZero n] (a : Fin h → ZMod n) (i : Fin h) (m : ℤ) :
    Sampling.wave m (embed n a i).val = ZMod.stdAddChar (a i * (m : ZMod n)) := by
  rw [Sampling.wave, fourier_coe_apply]
  have he : (embed n a i).val = ((a i).val : ℚ) / n := rfl
  rw [he]
  conv_rhs =>
    rw [← ZMod.natCast_zmod_val (a i), ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem phase_sum (n : ℕ) [NeZero n] (w : Fin h → ZMod n) :
    (∑ a : Fin h → ZMod n, ∏ i, Sampling.wave (w i).val (embed n a i).val) =
      if w = 0 then (n : ℂ)^h else 0 := by
  simp_rw [wave_embed, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← Fintype.prod_sum (fun i : Fin h => fun x : ZMod n => ZMod.stdAddChar (x * w i))]
  simp_rw [fun i => AddChar.sum_mulShift (w i) (ZMod.isPrimitive_stdAddChar _),
    ZMod.card, Nat.cast_ite, Nat.cast_zero, Finset.prod_ite_zero]
  simp [funext_iff]

local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

theorem spectral_sum (j : ℕ) (f : Spectrum h → ℝ) (hf : Integrable f (spectral h)) :
    (∫ z, (cutoff h j).indicator f z ∂spectral h) =
      ∫ β : Fin h → ℝ, ∑ a : Fin h → ZMod j.factorial, f (embed j.factorial a, β) := by
  let S := Finset.univ.map (embed (h := h) j.factorial)
  let C := {θ : Frequency h | ∀ i, (θ i).val.den ∣ j.factorial}
  have he : C = (S : Set (Frequency h)) := by
    rw [show C = Set.range (embed j.factorial) from (range_embed j.factorial).symm]
    ext θ
    simp [S]
  have hc : MeasurableSet C := (Set.to_countable _).measurableSet
  unfold spectral at hf ⊢
  rw [integral_prod_symm _ (hf.indicator (cutoff_measurable h j))]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with β hβ
  have ht (θ : Frequency h) :
      (cutoff h j).indicator f (θ,β) = C.indicator (fun t => f (t,β)) θ := by
    by_cases hh : θ ∈ C
    · exact (Set.indicator_of_mem (show (θ,β) ∈ cutoff h j from hh) _).trans
        (Set.indicator_of_mem hh (fun t => f (t,β))).symm
    · rw [Set.indicator_of_notMem (show (θ,β) ∉ cutoff h j from hh), Set.indicator_of_notMem hh]
  simp_rw [ht]
  rw [integral_indicator hc, he, setIntegral_finset S hβ.integrableOn]
  simp [S, Finset.sum_map, measureReal_def]

end FiniteBorsuk.MatrixModel.Characters
