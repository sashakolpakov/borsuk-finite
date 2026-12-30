import PointCount.PrefixPopulation

/-!
Direct verification of the two modular directions in the Section 7
sieve. Modulo the dyadic component, P is the vector z₀ of the
manuscript and V vanishes. At odd primes the last four coordinates
of P and V are (1,a,b,0) and (0,−b,a,1), with other coordinates zero.
This is a common permutation of the two standard null directions,
in the coordinates where both u and v vanish. The proof only needs
the displayed congruences, checked directly modulo the full J.
-/

set_option autoImplicit false
namespace PointCount.Paper
open Configuration Prefix SieveData

private def a := u 0 % J
private def b := u 1 % J
private def s := u 3 % J
private def D := 1 - s
private def P : Vector9 := fun i =>
  match i.val with
  | 1 => s
  | 2 => s
  | 3 => -2*s
  | 5 => 1
  | 6 => a
  | 7 => D*b
  | _ => 0
private def W : Vector9 := fun i =>
  match i.val with
  | 6 => -b
  | 7 => a
  | 8 => 1
  | _ => 0
private def V : Vector9 := fun i => D * W i

private theorem probe : Slice J u v P V W D := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide +kernel

theorem kernel_basis : Basis J u v w detInverse := by
  apply prefix_basis.down
  apply Int.natCast_dvd_natCast.mpr
  rw [modulus]
  simpa only [Nat.pow_one] using Nat.pow_dvd_pow J (by decide : 1 ≤ 32)

def kernelTest := Test J u v w detInverse

/-- The normalized mean J·(# hits)/J⁷ is at least 1/2. -/
theorem kernel_lower (o : Param) :
    J^7 ≤ 2*J*Prefix.count o J kernelTest :=
  probe.mean kernel_basis J_pos (by decide +kernel) o

end PointCount.Paper
