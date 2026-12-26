module

public import FiniteBorsuk.MatrixSplitEncoder

/-!
# Independent noise on the split chart

A second copy of the tower supplies an unrestricted additive matrix
through its Z coordinate. Multiplication by j! makes this noise vanish
at level j. All readings are compatible at different precisions.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open Pivot.Mesh
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] baseMetric baseMeas stateMetric stateMeas residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ b : ℕ}

def put (x : Pivot.Mesh.Space k ℓ) (z : ↥(coherent k ℓ)) : State k ℓ :=
  (fun i => Set.projIcc (-1) 1 (by norm_num) (x i), z)

theorem continuous_put : Continuous (Function.uncurry (put (k := k) (ℓ := ℓ))) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  exact continuous_projIcc.comp ((continuous_apply i).comp continuous_fst)

def plus (x y : ↥(coherent k ℓ)) : ↥(coherent k ℓ) :=
  ⟨fun s => x.val s + y.val s, fun i j h a => by
    simp only [Pi.add_apply, map_add, x.prop i j h a, y.prop i j h a]⟩

theorem continuous_plus : Continuous (Function.uncurry (plus (k := k) (ℓ := ℓ))) := by
  refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
  exact (continuous_of_discreteTopology
    (f := fun p : Digits k ℓ s × Digits k ℓ s => p.1 + p.2)).comp
      (((continuous_apply s).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_apply s).comp (continuous_subtype_val.comp continuous_snd)))

def noise (j : ℕ) (u : Base k ℓ) : ↥(coherent k ℓ) :=
  ⟨fun s a => (j.factorial : ZMod s.factorial) * (project s u).Z a.1 a.2,
    fun i s h a => by
      rw [map_mul, map_natCast]
      exact congrArg ((j.factorial : ZMod i.factorial) * ·)
        (congrArg (fun p : Level k ℓ i => p.Z a.1 a.2) (u.prop i s h))⟩

theorem noise_val (j : ℕ) (u : Base k ℓ) (s : ℕ) (a : Axis k ℓ) :
    (noise j u).val s a = (j.factorial : ZMod s.factorial) * (project s u).Z a.1 a.2 := rfl

theorem continuous_noise (j : ℕ) : Continuous (noise (k := k) (ℓ := ℓ) j) := by
  refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
  exact (continuous_of_discreteTopology (f := fun p : Level k ℓ s =>
    fun a : Axis k ℓ => (j.factorial : ZMod s.factorial) * p.Z a.1 a.2)).comp
      (continuous_project s)

namespace Layout

variable (D : Layout k ℓ b)

def reading (g : Base k b) : ↥(coherent k ℓ) :=
  ⟨fun s => D.value s (project s g), fun i s h a =>
    (D.value_red h (project s g) a).trans (congrArg (fun u => D.value i u a) (g.prop i s h))⟩

theorem continuous_reading : Continuous D.reading :=
  Continuous.subtype_mk (continuous_pi fun s =>
    (continuous_of_discreteTopology (f := D.value s)).comp (continuous_project s)) _

def noisy (j : ℕ) (g : Base k b) (u : Base k ℓ) : ↥(coherent k ℓ) :=
  plus (D.reading g) (noise j u)

theorem noisy_val (j : ℕ) (g : Base k b) (u : Base k ℓ) (s : ℕ) (a : Axis k ℓ) :
    (D.noisy j g u).val s a =
      D.value s (project s g) a + (noise j u).val s a := rfl

theorem continuous_noisy (j : ℕ) : Continuous (Function.uncurry (D.noisy j)) :=
  continuous_plus.comp ((D.continuous_reading.comp continuous_fst).prodMk
    ((continuous_noise j).comp continuous_snd))

end Layout

end FiniteBorsuk.MatrixModel.Split
