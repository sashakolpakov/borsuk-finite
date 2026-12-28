module

public import FiniteBorsuk.HurwitzImagUnits
public import FiniteBorsuk.HurwitzDensity
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Lifting quaternionic units at finite precision

The norm detects invertibility over a commutative scalar ring. At
positive precision a lift of a unit remains a unit, including at 2.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart

open scoped Quaternion
open Quaternion (normSq)

section Reduction

variable {R S : Type*} [CommRing R] [CommRing S]

theorem quatMap_normSq (f : R →+* S) (x : ℍ[R]) :
    normSq (quatMap f x) = f (normSq x) := by
  simp [Quaternion.normSq_def', quatMap]

/-- No assumption on the split or division behavior of the quaternion
algebra is needed. -/
theorem quatMap_isUnit_iff (f : R →+* S) [IsLocalHom f] (x : ℍ[R]) :
    IsUnit (quatMap f x) ↔ IsUnit x := by
  refine ⟨fun h => unit_of_normSq ?_, fun h => h.map (quatMap f)⟩
  rw [← isUnit_map_iff f, ← quatMap_normSq]
  exact h.map normSq

theorem quatMap_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (quatMap f) := by
  intro y
  obtain ⟨a,ha⟩ := hf y.re
  obtain ⟨b,hb⟩ := hf y.imI
  obtain ⟨c,hc⟩ := hf y.imJ
  obtain ⟨d,hd⟩ := hf y.imK
  exact ⟨⟨a,b,c,d⟩, Quaternion.ext _ _ ha hb hc hd⟩

theorem quatMap_unit_surjective {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (Units.map (quatMap f).toMonoidHom) := by
  intro r
  obtain ⟨s,hs⟩ := quatMap_surjective hf r.val
  have hu : IsUnit s := (quatMap_isUnit_iff f s).mp (hs.symm ▸ r.isUnit)
  exact ⟨hu.unit, Units.ext hs⟩

end Reduction

variable {p : ℕ} [hp : Fact p.Prime]

/-- Lift the four least nonnegative representatives. -/
def quatLift (j : ℕ) (x : ℍ[ZMod (p^j)]) : ℍ[ℤ_[p]] :=
  ⟨x.re.val, x.imI.val, x.imJ.val, x.imK.val⟩

theorem quatLift_spec (j : ℕ) (x : ℍ[ZMod (p^j)]) :
    quatMap (PadicInt.toZModPow j) (quatLift j x) = x := by
  ext <;> simp [quatMap, quatLift]

theorem quatLift_isUnit {j : ℕ} (hj : 0 < j) (x : ℍ[ZMod (p^j)]ˣ) :
    IsUnit (quatLift j x.val) := by
  have : Fact (1 < p ^ j) := ⟨one_lt_pow₀ hp.out.one_lt hj.ne'⟩
  rw [← quatMap_isUnit_iff (PadicInt.toZModPow j), quatLift_spec]
  exact x.isUnit

theorem unit_lift (j : ℕ) (r : ℍ[ZMod (p^j)]ˣ) :
    ∃ s : ℍ[ℤ_[p]]ˣ, quatMap (PadicInt.toZModPow j) s.val = r.val := by
  cases j with
  | zero =>
    refine ⟨1, ?_⟩
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Quaternion.ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ j =>
    exact ⟨(quatLift_isUnit (Nat.succ_pos _) r).unit, quatLift_spec _ _⟩

theorem unit_reduction_surjective (j : ℕ) :
    Function.Surjective (Units.map (quatMap (PadicInt.toZModPow (p := p) j)).toMonoidHom) := by
  intro r
  obtain ⟨s,hs⟩ := unit_lift j r
  exact ⟨s, Units.ext hs⟩

end FiniteBorsuk.Hurwitz.Chart
