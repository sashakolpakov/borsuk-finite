module

public import FiniteBorsuk.RankCapScalars
public import FiniteBorsuk.RankCapProfile

/-! # Parameters for rank-one columns -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Quaternion
namespace FiniteBorsuk.RankCap

variable (K : Type) [NormedDivisionRing K] [StarRing K]
  [InnerProductSpace ℝ K] [Scalars K] (n : ℕ) [Fact (3 ≤ n)]

/-- The beta exponents for an m-dimensional line in an mn-dimensional space. -/
def params : Beta where
  u := Module.finrank ℝ K/2 - 1
  v := (n-1)*(Module.finrank ℝ K/2)-1
  small := by rcases Scalars.dim (K:=K) with h|h <;> omega
  gap := by
    have hn : 3 ≤ n := Fact.out
    rcases Scalars.dim (K:=K) with h|h <;> rw [h] <;> omega

theorem params_left : Module.finrank ℝ K = 2*(params K n).u+2 := by
  unfold params
  dsimp only
  rcases Scalars.dim (K:=K) with h|h <;> omega

theorem params_right : (n-1)*Module.finrank ℝ K = 2*(params K n).v+2 := by
  have hn : 3 ≤ n := Fact.out
  unfold params
  dsimp only
  rcases Scalars.dim (K:=K) with h|h <;> rw [h] <;> omega

theorem params_m : (params K n).m = Module.finrank ℝ K := by
  have h := params_left K n
  unfold Beta.m
  exact_mod_cast (show 2*((params K n).u+1) = Module.finrank ℝ K by omega)

theorem params_N [FiniteDimensional ℝ K] :
    (params K n).N = Module.finrank ℝ (V K n) := by
  have h := params_left K n
  have g := params_right K n
  have hn : 3 ≤ n := Fact.out
  rw [Nat.sub_mul,one_mul] at g
  have hx : 1 * Module.finrank ℝ K ≤ n * Module.finrank ℝ K :=
    Nat.mul_le_mul_right _ (by omega)
  rw [one_mul] at hx
  rw [Beta.N, dim]
  exact_mod_cast (show 2*((params K n).u+(params K n).v+2) = n * Module.finrank ℝ K by omega)

end FiniteBorsuk.RankCap
