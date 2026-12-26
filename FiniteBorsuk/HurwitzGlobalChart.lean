module

public import FiniteBorsuk.HurwitzOrderImage
public import FiniteBorsuk.HurwitzCount

/-!
# One quaternionic null chart over the additive order

The Chinese remainder isomorphism transports the local hyperbolic
vectors and all point coordinates into the ring modulo q. The empty
product at q = 1 is included.
-/

@[expose] public noncomputable section
open Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical Quaternion

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice
attribute [local instance] primeFact residueTopology residueDiscrete

def quats (i : Frequency) : Residue i ≃+ (Fin 5 → ℍ[ZMod (precision i)]) where
  toFun x j := ⟨x (j,0),x (j,1),x (j,2),x (j,3)⟩
  invFun y k := Quaternion.equivTuple _ (y k.1) k.2
  left_inv x := by
    funext k
    obtain ⟨j,l⟩ := k
    fin_cases l <;> rfl
  right_inv y := by funext j; rfl
  map_add' _ _ := by funext j; rfl

variable {i : Frequency}

def factorRing (p : Factors i) : ZMod (precision i) →+* ZMod (p.val ^ exponent p) :=
  (Pi.evalRingHom _ p).comp (ZMod.equivPi (precision i) i.finite.ne').toRingHom

def joinCoordinate (i : Frequency) (x : ∀ p : Factors i, ZMod (p.val ^ exponent p)) :=
  (ZMod.equivPi (precision i) i.finite.ne').symm x

lemma factor_join (p : Factors i) (x : ∀ p : Factors i, ZMod (p.val ^ exponent p)) :
    factorRing p (joinCoordinate i x) = x p :=
  congrFun ((ZMod.equivPi (precision i) i.finite.ne').apply_symm_apply x) p

def joinQuat (i : Frequency) (x : ∀ p : Factors i, ℍ[ZMod (p.val ^ exponent p)]) :
    ℍ[ZMod (precision i)] :=
  ⟨joinCoordinate i (fun p => (x p).re),joinCoordinate i (fun p => (x p).imI),
    joinCoordinate i (fun p => (x p).imJ),joinCoordinate i (fun p => (x p).imK)⟩

theorem quat_join (p : Factors i) (x : ∀ p : Factors i, ℍ[ZMod (p.val ^ exponent p)]) :
    quatMap (factorRing p) (joinQuat i x) = x p :=
  Quaternion.ext _ _ (factor_join p (fun p => (x p).re))
    (factor_join p (fun p => (x p).imI)) (factor_join p (fun p => (x p).imJ))
    (factor_join p (fun p => (x p).imK))

theorem quat_ext {x y : ℍ[ZMod (precision i)]}
    (h : ∀ p : Factors i, quatMap (factorRing p) x = quatMap (factorRing p) y) :
    x = y := by
  apply Quaternion.ext
  all_goals
    apply (ZMod.equivPi (precision i) i.finite.ne').injective
    funext p
  · exact congrArg QuaternionAlgebra.re (h p)
  · exact congrArg QuaternionAlgebra.imI (h p)
  · exact congrArg QuaternionAlgebra.imJ (h p)
  · exact congrArg QuaternionAlgebra.imK (h p)

theorem unit_global {x : ℍ[ZMod (precision i)]}
    (h : ∀ p : Factors i, IsUnit (quatMap (factorRing p) x)) :
    IsUnit x := by
  choose u hu using h
  let y := joinQuat i (fun p => (↑(u p)⁻¹ : ℍ[ZMod (p.val ^ exponent p)]))
  refine ⟨⟨x,y,?_,?_⟩,rfl⟩
  · apply quat_ext
    intro p
    rw [map_mul,map_one,← hu p,show y = _ from rfl,quat_join]
    exact Units.mul_inv _
  · apply quat_ext
    intro p
    rw [map_mul,map_one,← hu p,show y = _ from rfl,quat_join]
    exact Units.inv_mul _

variable (A : System)

def globalV (i : Frequency) (j : Fin 5) : ℍ[ZMod (precision i)] :=
  joinQuat i (fun p => reduced (p := (factorPrime p).val.val) (exponent p) (A (factorPrime p).val).v j)

lemma factor_v (p : Factors i) :
    quatMap (factorRing p) ∘ A.globalV i =
      reduced (p := (factorPrime p).val.val) (exponent p) (A (factorPrime p).val).v :=
  funext fun _ => quat_join p _

lemma factor_point (p : Factors i) (x : A.Frame i) :
    quatMap (factorRing p) ∘ quats i (A.orderPoint i x) =
      point (Heis.equiv (A.lower p x)) := by
  funext j
  exact Quaternion.ext _ _ (A.read_order p x (j,0)) (A.read_order p x (j,1))
    (A.read_order p x (j,2)) (A.read_order p x (j,3))

theorem global_chart (i : Frequency) :
    ∃ v : Fin 5 → ℍ[ZMod (precision i)], form v v = 0 ∧
      ∀ x : A.Frame i, unitMask v (quats i (A.orderPoint i x)) := by
  refine ⟨A.globalV i,?_,fun x => ⟨?_,?_⟩⟩
  · apply quat_ext
    intro p
    rw [map_zero,quatMap_form,A.factor_v]
    exact ((A (factorPrime p).val).hyp (exponent p)).vv
  · apply Quaternion.coe_injective
    rw [← form_self,Quaternion.coe_zero]
    apply quat_ext
    intro p
    rw [map_zero,quatMap_form,A.factor_point,form_self]
    let z := A.lower p x
    have hh := (A (factorPrime p).val).hyp (exponent p)
    exact (congrArg (fun t : ZMod (p.val ^ exponent p) => (t : ℍ[ZMod (p.val ^ exponent p)]))
      (null_Y hh z.z.property z.pure z.r.val)).trans Quaternion.coe_zero
  · apply unit_global
    intro p
    rw [quatMap_form,A.factor_v,A.factor_point]
    let z := A.lower p x
    have hh := (A (factorPrime p).val).hyp (exponent p)
    exact (recover_unit hh z.z.property z.t z.r.val).symm ▸ z.r.isUnit

end FiniteBorsuk.Hurwitz.Chart.Local.System
