module

public import FiniteBorsuk.HurwitzGroup
public import FiniteBorsuk.HurwitzImagMass
public import Mathlib.Topology.Algebra.Group.Basic
public import FiniteBorsuk.HurwitzUnitLift
public import Mathlib.Topology.Metrizable.Basic

/-!
# Local compact groups for rank five

A parameter is a compatible family of elements of the finite Heisenberg
groups. We exhibit simultaneous lifts by taking an integral parameter
and reducing at every precision.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local.IntegralFrame

open scoped Quaternion Classical
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {k j : ℕ}

abbrev Fiber (A : IntegralFrame p) (j : ℕ) :=
  Heis (reduced j A.u) (reduced j A.v)

instance fiberFintype (A : IntegralFrame p) (j : ℕ) : Fintype (A.Fiber j) :=
  Fintype.ofEquiv (A.Triple j) Heis.equiv.symm

instance fiberTopology (A : IntegralFrame p) (j : ℕ) : TopologicalSpace (A.Fiber j) := ⊥
instance fiberDiscrete (A : IntegralFrame p) (j : ℕ) : DiscreteTopology (A.Fiber j) := ⟨rfl⟩

theorem reduce_comp (x : Fin 5 → ℤ_[p]) (j : ℕ) :
    quatMap (PadicInt.toZModPow j) ∘ scalar x = reduced j x := by
  funext i
  ext <;> simp [scalar, reduced, quatMap]

private theorem qext {x y : ℍ[ℤ_[p]]}
    (h : ∀ j, quatMap (PadicInt.toZModPow j) x = quatMap (PadicInt.toZModPow j) y) :
    x = y := by
  apply Quaternion.ext <;> apply PadicInt.ext_of_toZModPow.mp <;> intro j
  · exact congrArg QuaternionAlgebra.re (h j)
  · exact congrArg QuaternionAlgebra.imI (h j)
  · exact congrArg QuaternionAlgebra.imJ (h j)
  · exact congrArg QuaternionAlgebra.imK (h j)

variable (A : IntegralFrame p)

theorem integral_hyp : Hyperbolic (scalar A.u) (scalar A.v) := by
  constructor <;> apply qext <;> intro j <;>
    simp only [quatMap_form, reduce_comp, map_zero, map_one,
      (A.hyp j).uu, (A.hyp j).uv, (A.hyp j).vv]

def cast (p : ℕ) (hk : k ≤ j) : ZMod (p^j) →+* ZMod (p^k) :=
  ZMod.castHom (pow_dvd_pow p hk) _

theorem cast_adic (hk : k ≤ j) (x : ℤ_[p]) :
    cast p hk (PadicInt.toZModPow j x) = PadicInt.toZModPow k x :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow k j hk) x

theorem cast_quat (hk : k ≤ j) (x : ℍ[ℤ_[p]]) :
    quatMap (cast p hk) (quatMap (PadicInt.toZModPow j) x) =
      quatMap (PadicInt.toZModPow k) x := by
  ext <;> simp only [quatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, cast_adic]

theorem cast_comp (hk : k ≤ j) (x : Fin 5 → ℤ_[p]) :
    quatMap (cast p hk) ∘ reduced j x = reduced k x := by
  rw [← reduce_comp, ← reduce_comp]
  exact funext fun _ => cast_quat _ _

def trunc (hk : k ≤ j) : A.Fiber j →* A.Fiber k :=
  Heis.reduceTo _ (cast_comp hk _) (cast_comp hk _)

def modLevel (j : ℕ) : Heis (scalar A.u) (scalar A.v) →* A.Fiber j :=
  Heis.reduceTo _ (reduce_comp _ j) (reduce_comp _ j)

theorem trunc_modLevel (hk : k ≤ j) (x : Heis (scalar A.u) (scalar A.v)) :
    A.trunc hk (A.modLevel j x) = A.modLevel k x := by
  apply Heis.ext
  · apply Units.ext
    rw [trunc, modLevel, modLevel, Heis.reduceTo_r, Heis.reduceTo_r, Heis.reduceTo_r, cast_quat]
  · apply Subtype.ext
    rw [trunc, modLevel, modLevel, Heis.reduceTo_z, Heis.reduceTo_z, Heis.reduceTo_z]
    exact funext fun _ => cast_quat _ _
  · rw [trunc, modLevel, modLevel, Heis.reduceTo_t, Heis.reduceTo_t, Heis.reduceTo_t, cast_quat]

/-- A closed subgroup of a countable product of finite groups. -/
def compatible : Subgroup (∀ j, A.Fiber j) where
  carrier := {x | ∀ k j (hk : k ≤ j), A.trunc hk (x j) = x k}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := by
    intro x y hx hy k j hk
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx k j hk) (hy k j hk))
  inv_mem' := by
    intro x hx k j hk
    exact (map_inv _ _).trans (congrArg Inv.inv (hx k j hk))

instance compact : CompactSpace A.compatible := by
  have hc : IsClosed (A.compatible : Set (∀ j, A.Fiber j)) := by
    change IsClosed {x : ∀ j, A.Fiber j | ∀ k j (hk : k ≤ j), A.trunc hk (x j) = x k}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun hk => ?_
    exact isClosed_eq ((continuous_of_discreteTopology (f := A.trunc hk)).comp
      (continuous_apply j)) (continuous_apply k)
  exact isCompact_iff_compactSpace.mp hc.isCompact

def proj (j : ℕ) : A.compatible →* A.Fiber j where
  toFun x := x.val j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_continuous (j : ℕ) : Continuous (A.proj j) :=
  (continuous_apply j).comp continuous_subtype_val


theorem proj_surjective (j : ℕ) : Function.Surjective (A.proj j) := by
  intro x
  have hs : Function.Surjective (A.modLevel j) :=
    Heis.reduceTo_surjective (reduce_comp A.u j) (reduce_comp A.v j) A.integral_hyp (ZMod.ringHom_surjective _) (unit_lift j)
  obtain ⟨y,hy⟩ := hs x
  exact ⟨⟨fun i => A.modLevel i y, fun _ _ hk => A.trunc_modLevel hk y⟩, hy⟩

end FiniteBorsuk.Hurwitz.Chart.Local.IntegralFrame
