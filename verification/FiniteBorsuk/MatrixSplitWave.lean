module

public import FiniteBorsuk.MatrixSplitEncoder
public import FiniteBorsuk.MatrixSplitMass
public import FiniteBorsuk.MatrixCharacters

/-!
# The arithmetic Fourier factor on the split grid

A frequency of denominator q reads the state at level q and reduces
from q! to q. Whenever q divides j!, coherence allows the same reading
directly from level j. This identifies the phase with the characters of
the equations on the ordered group difference.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Layout

open Pivot Pivot.Mesh Finset
open scoped Classical

attribute [local instance] baseMetric baseMeas
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ b h : ℕ}

private theorem read_mod (q j : ℕ) [NeZero q] (hd : q ∣ j.factorial)
    (x : State k ℓ) (r : Fin k) (t : Fin ℓ) :
    Mesh.reduce q (x.2.val q) r t =
      ZMod.castHom hd (ZMod q) (x.2.val j (r,t)) := by
  rw [Mesh.reduce, Matrix.of_apply,
    ← x.2.prop q (max q j) (le_max_left _ _) (r,t),
    ← x.2.prop j (max q j) (le_max_right _ _) (r,t),
    ← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_comp]

private theorem expand_char {q : ℕ} (ψ : AddChar (ZMod q) ℂ)
    (s : Finset (Fin h)) (f : Fin h → ZMod q) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, ψ.map_add_eq_mul, ih]

variable (D : Layout k ℓ b) {A : Domain k ℓ} (hA : A.residues = D.residues)
    (R : ℝ) (M : Equations k h) (j : ℕ) (x y : Base k b) (p p' : Mesh.Space k ℓ)

private theorem encoded_gram (q : ℕ) [NeZero q] (hd : q ∣ j.factorial) (r s : Fin k) :
    residueGram q ((D.encoder hA).point R (x,p)) ((D.encoder hA).point R (y,p')) r s =
      ZMod.castHom hd (ZMod q)
        (((2 : ZMod j.factorial) • C (project j (x * y⁻¹))) r s) := by
  rw [map_mul, map_inv, ← D.gram, residueGram, gramAt, Matrix.mul_apply, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_apply, map_mul]
  exact congrArg₂ (· * ·)
    (read_mod q j hd ((D.encoder hA).point R (x,p)) r t)
    (read_mod q j hd ((D.encoder hA).point R (y,p')) s t)

local instance (θ : Frequency h) : NeZero (commonDen θ) := ⟨(commonDen_pos θ).ne'⟩

/-- Evaluation of the arithmetic wave on any factorial level that carries
the denominator of the rational frequency. -/
theorem finiteWave_eq (θ : Frequency h) (hd : commonDen θ ∣ j.factorial) :
    finiteWave M θ ((D.encoder hA).point R (x,p), (D.encoder hA).point R (y,p')) =
      ∏ i, Sampling.wave
        (equations M j.factorial ((2 : ZMod j.factorial) • C (project j (x*y⁻¹))) i).val
        (θ i).val := by
  have he (i : Fin h) :
      Pivot.test M (residueGram (commonDen θ)
        ((D.encoder hA).point R (x,p)) ((D.encoder hA).point R (y,p'))) i =
      ((equations M j.factorial
        ((2 : ZMod j.factorial) • C (project j (x*y⁻¹))) i).val : ZMod (commonDen θ)) := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    change _ = ZMod.castHom hd (ZMod (commonDen θ))
      (Pivot.test M ((2 : ZMod j.factorial) • C (project j (x*y⁻¹))) i)
    simp only [Pivot.test, map_sum, map_mul, map_intCast,
      D.encoded_gram hA R j x y p p' (commonDen θ) hd]
  rw [finiteWave, arithmeticPhase, expand_char]
  refine prod_congr rfl fun i _ => ?_
  rw [← digit_phase θ rfl, Int.cast_natCast, he]

/-- Finite Fourier inversion at all characters of the j-th factorial quotient. -/
theorem phase_sum :
    (∑ a : Fin h → ZMod j.factorial,
      finiteWave M (Characters.embed j.factorial a)
        ((D.encoder hA).point R (x,p), (D.encoder hA).point R (y,p'))) =
      if x*y⁻¹ ∈ event M b j then (j.factorial : ℂ)^h else 0 := by
  simp_rw [fun a => D.finiteWave_eq hA R M j x y p p' (Characters.embed j.factorial a)
    (Characters.commonDen_embed_dvd j.factorial a)]
  rw [Characters.phase_sum]
  by_cases he : equations M j.factorial ((2 : ZMod j.factorial) • C (project j (x*y⁻¹))) = 0
  · rw [ite_eq_left he, ite_eq_left (show x*y⁻¹ ∈ event M b j from he)]
  · rw [ite_eq_right he, ite_eq_right (show x*y⁻¹ ∉ event M b j from he)]

end FiniteBorsuk.MatrixModel.Split.Layout
