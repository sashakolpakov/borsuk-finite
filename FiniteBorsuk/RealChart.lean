module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Arithmetic chart for the real finite transfer

All formulas in this file work over arbitrary commutative rings, in
particular both p-adic integers and their finite quotient rings.
-/

@[expose] public section
noncomputable section
namespace FiniteBorsuk.RealTransfer

/-- A hyperbolic plane with an ordered null basis in the ambient lattice. -/
structure Plane (R : Type*) [CommRing R] (n : ℕ) where
  u : Fin n → R
  v : Fin n → R
  uu : u ⬝ᵥ u = 0
  vv : v ⬝ᵥ v = 0
  uv : u ⬝ᵥ v = 1

namespace Plane

variable {R : Type*} [CommRing R] {n : ℕ} (P : Plane R n)

theorem vu : P.v ⬝ᵥ P.u = 1 := (dotProduct_comm ..).trans P.uv

def L : Submodule R (Fin n → R) where
  carrier := {x | x ⬝ᵥ P.u = 0 ∧ x ⬝ᵥ P.v = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp [add_dotProduct, ha, ha', hb, hb']
  smul_mem' := by
    rintro r a ⟨ha, ha'⟩
    simp [smul_dotProduct, ha, ha']

theorem mem_L {x : Fin n → R} : x ∈ P.L ↔ x ⬝ᵥ P.u = 0 ∧ x ⬝ᵥ P.v = 0 := Iff.rfl

/-- The projection along the null plane. -/
def proj (x : Fin n → R) : P.L :=
  ⟨x - (x ⬝ᵥ P.v) • P.u - (x ⬝ᵥ P.u) • P.v, by
    simp [mem_L, sub_dotProduct, smul_dotProduct, P.uu, P.vv, P.uv, P.vu]⟩

def assemble (t : R × P.L × R) : Fin n → R :=
  t.1 • P.u + t.2.1.val + t.2.2 • P.v

theorem assemble_u (t : R × P.L × R) : P.assemble t ⬝ᵥ P.u = t.2.2 := by
  simp [assemble, add_dotProduct, smul_dotProduct, P.uu, P.vu, (P.mem_L.mp t.2.1.prop).1]

theorem assemble_v (t : R × P.L × R) : P.assemble t ⬝ᵥ P.v = t.1 := by
  simp [assemble, add_dotProduct, smul_dotProduct, P.uv, P.vv, (P.mem_L.mp t.2.1.prop).2]

theorem proj_assemble (t : R × P.L × R) : P.proj (P.assemble t) = t.2.1 := by
  apply Subtype.ext
  simp only [proj, assemble_v, assemble_u]
  unfold assemble
  abel

/-- The coordinate splitting is a bijection even at the prime two. -/
def split : (Fin n → R) ≃ R × P.L × R where
  toFun x := (x ⬝ᵥ P.v, P.proj x, x ⬝ᵥ P.u)
  invFun := P.assemble
  left_inv x := by simp only [assemble, proj]; abel
  right_inv t := by simp [assemble_v, assemble_u, proj_assemble]

theorem assemble_dot (t s : R × P.L × R) :
    P.assemble t ⬝ᵥ P.assemble s =
      t.1 * s.2.2 + t.2.2 * s.1 + t.2.1.val ⬝ᵥ s.2.1.val := by
  rw [show P.assemble s = s.1 • P.u + s.2.1.val + s.2.2 • P.v from rfl,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, assemble_u, assemble_v,
    dotProduct_comm _ s.2.1.val]
  simp only [assemble, dotProduct_add, dotProduct_smul,
    (P.mem_L.mp s.2.1.prop).1, (P.mem_L.mp s.2.1.prop).2,
    smul_eq_mul, dotProduct_comm s.2.1.val t.2.1.val]
  ring

/-- The essential arithmetic chart from Section 3. -/
def chart (b : P.L) : Fin n → R :=
  P.assemble (1, (2 : R) • b, -2 * (b.val ⬝ᵥ b.val))

theorem chart_v (b : P.L) : P.chart b ⬝ᵥ P.v = 1 := P.assemble_v _

theorem chart_dot (b c : P.L) :
    P.chart b ⬝ᵥ P.chart c = -2 * ((b.val - c.val) ⬝ᵥ (b.val - c.val)) := by
  rw [chart, chart, assemble_dot]
  simp only [Submodule.coe_smul_of_tower, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    sub_dotProduct, dotProduct_sub, dotProduct_comm c.val b.val]
  ring

theorem chart_eq_iff (b c : P.L) :
    P.chart b = P.chart c ↔ (2 : R) • b = (2 : R) • c := by
  constructor
  · intro h
    simpa only [chart, proj_assemble] using congrArg P.proj h
  · intro h
    have h' : (2 : R) • b.val = (2 : R) • c.val := congrArg Subtype.val h
    have hq : -2 * (b.val ⬝ᵥ b.val) = -2 * (c.val ⬝ᵥ c.val) := by
      rw [neg_mul, neg_mul, ← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, h',
        smul_dotProduct, ← dotProduct_smul, h', dotProduct_smul]
    rw [chart, chart, h, hq]

theorem chart_injective [IsDomain R] [NeZero (2 : R)] : Function.Injective P.chart := by
  intro b c h
  exact smul_right_injective P.L (NeZero.ne (2 : R)) ((P.chart_eq_iff b c).mp h)

variable {S : Type*} [CommRing S]

def map (f : R →+* S) : Plane S n where
  u := f ∘ P.u
  v := f ∘ P.v
  uu := by rw [← f.map_dotProduct, P.uu, map_zero]
  vv := by rw [← f.map_dotProduct, P.vv, map_zero]
  uv := by rw [← f.map_dotProduct, P.uv, map_one]

def mapL (f : R →+* S) (b : P.L) : (P.map f).L :=
  ⟨f ∘ b.val, by
    rw [mem_L]
    change (f ∘ b.val) ⬝ᵥ (f ∘ P.u) = 0 ∧ (f ∘ b.val) ⬝ᵥ (f ∘ P.v) = 0
    rw [← f.map_dotProduct, ← f.map_dotProduct, (P.mem_L.mp b.prop).1,
      (P.mem_L.mp b.prop).2, map_zero]
    exact ⟨rfl, rfl⟩⟩

theorem mapL_surjective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (P.mapL f) := by
  intro b
  choose x hx using fun i => hf (b.val i)
  have hx' : f ∘ x = b.val := funext hx
  have hu : f (x ⬝ᵥ P.u) = 0 := by
    rw [f.map_dotProduct, hx']
    exact ((P.map f).mem_L.mp b.prop).1
  have hv : f (x ⬝ᵥ P.v) = 0 := by
    rw [f.map_dotProduct, hx']
    exact ((P.map f).mem_L.mp b.prop).2
  refine ⟨P.proj x, Subtype.ext ?_⟩
  ext i
  simp [mapL, proj, hu, hv, hx]

theorem map_chart (f : R →+* S) (b : P.L) :
    f ∘ P.chart b = (P.map f).chart (P.mapL f b) := by
  ext i
  simp only [chart, assemble, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, mapL, map, map_add, map_mul, map_one, map_neg,
    map_ofNat, f.map_dotProduct]
  rfl

end Plane
end FiniteBorsuk.RealTransfer
