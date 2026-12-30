module

public import FiniteBorsuk.RankCapScalars
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Volume-preserving split into a right line and its complement -/

@[expose] public noncomputable section
open MeasureTheory WithLp Metric
open scoped RealInnerProductSpace

namespace FiniteBorsuk.RankCap
variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  {n : ℕ}

variable (K) in
def axis (i : Fin n) : U K n :=
  ⟨PiLp.single 2 i 1, by rw [mem_sphere_zero_iff_norm]; simp⟩

omit [InnerProductSpace ℝ K] in
theorem axis_H (x : V K n) (i : Fin n) : H (axis K i).val x = x i := by
  rw [H,Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ hj
    simp [axis,hj]
  · simp

omit [InnerProductSpace ℝ K] in
theorem axis_ortho {i j : Fin n} (h : i ≠ j) : H (axis K i).val (axis K j).val = 0 := by
  rw [axis_H]; simp [axis,h]

namespace Split
local notation "E" => V K (n+1)
local notation "Tail" => V K n

def join (z : K) (w : Tail) : E := toLp 2 (Fin.cons z w.ofLp)

omit [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] in
@[simp] theorem join_zero (z : K) (w : Tail) : join z w 0 = z := rfl
omit [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] in
@[simp] theorem join_succ (z : K) (w : Tail) (i : Fin n) : join z w i.succ = w i := rfl

omit [StarRing K] in
theorem join_norm (z : K) (w : Tail) :
    ‖join z w‖^2 = ‖z‖^2 + ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq z,
    ← real_inner_self_eq_norm_sq w,PiLp.inner_apply, PiLp.inner_apply w,
    Fin.sum_univ_succ]
  simp only [join_zero,join_succ]

def joinLinear : WithLp 2 (K × Tail) →ₗ[ℝ] E where
  toFun p := join p.fst p.snd
  map_add' p q := by
    ext k
    cases k using Fin.cases <;> rfl
  map_smul' c p := by
    ext k
    cases k using Fin.cases <;> rfl

def joinIso : WithLp 2 (K × Tail) ≃ₗᵢ[ℝ] E := by
  let f : WithLp 2 (K × Tail) →ₗᵢ[ℝ] E :=
    ⟨joinLinear,fun p => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((join_norm p.fst p.snd).trans (WithLp.prod_norm_sq_eq_of_L2 p).symm)⟩
  apply LinearIsometryEquiv.ofSurjective f
  intro x
  let z := x 0
  let w : Tail := toLp 2 (fun i => x i.succ)
  refine ⟨toLp 2 (z,w),?_⟩
  change join z w = x
  ext k
  cases k using Fin.cases <;> rfl

omit [StarRing K] in
theorem continuous_join : Continuous (Function.uncurry (join (K:=K) (n:=n))) :=
  joinIso.continuous.comp (WithLp.prod_continuous_toLp 2 K Tail)

omit [StarRing K] in
theorem join_preserving [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℝ K] :
    MeasurePreserving (Function.uncurry join)
      ((volume : Measure K).prod (volume : Measure Tail)) (volume : Measure E) :=
  (joinIso (K:=K) (n:=n)).measurePreserving.comp (WithLp.volume_preserving_toLp K Tail)

end Split
end FiniteBorsuk.RankCap
