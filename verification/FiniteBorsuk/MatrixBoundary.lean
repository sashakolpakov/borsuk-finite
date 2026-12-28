module

public import FiniteBorsuk.MatrixBoundaryBasic
public import FiniteBorsuk.MatrixHeatRows

/-!
# Null boundary for the Gaussian row domain

Each of the two inequalities on XXᵀ is tight at some nonzero test
vector on its own boundary. Along a positive ray the associated
quadratic form scales strictly at a tight vector, since the threshold
is positive. Each boundary therefore meets a positive ray at most once.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace FiniteBorsuk.MatrixModel.Gauss

variable {k ℓ : ℕ}

namespace RowBoundary

private def Q (x : Fin k × Fin ℓ → ℝ) (u : Fin k → ℝ) : ℝ :=
  ∑ a, (∑ i, u i * x (i,a)) ^ 2

private def N (u : Fin k → ℝ) : ℝ := ∑ i, u i ^ 2

private lemma N_pos {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < N u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

private lemma N_smul (a : ℝ) (u : Fin k → ℝ) : N (a • u) = a^2 * N u := by
  simp only [N,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private lemma Q_smul (x : Fin k × Fin ℓ → ℝ) (a : ℝ) (u : Fin k → ℝ) :
    Q x (a • u) = a^2 * Q x u := by
  simp only [Q,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_pow]

private lemma Q_scale (x : Fin k × Fin ℓ → ℝ) (a : ℝ) (u : Fin k → ℝ) :
    Q (a • x) u = a^2 * Q x u := by
  simp only [Q,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← Finset.mul_sum,mul_pow]

private lemma Q_strict {x : Fin k × Fin ℓ → ℝ} {u : Fin k → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < Q (c • x) u) :
    Q (a • x) u < Q (b • x) u := by
  rw [Q_scale] at hc
  rw [Q_scale,Q_scale]
  exact mul_lt_mul_of_pos_right (sq_lt_sq₀ ha.le (ha.trans hab).le |>.mpr hab)
    (pos_of_mul_pos_right hc (sq_nonneg _))

theorem upper (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    volume (frontier {x : Fin k × Fin ℓ → ℝ |
      RowBound (Matrix.of (fun i a => x (i,a)))}) = 0 := by
  let q := fun (x : Fin k × Fin ℓ → ℝ) (u : Fin k → ℝ) => Q x u - 2 * ℓ * N u
  have he : {x : Fin k × Fin ℓ → ℝ | RowBound (Matrix.of (fun i a => x (i,a)))} =
      {x | ∀ u, q x u ≤ 0} := by
    ext x
    simp only [RowBound,Matrix.of_apply,q,Q,N,sub_nonpos,Set.mem_ofPred_eq]
  have hc : Continuous (Function.uncurry q) := by unfold q Function.uncurry Q N; fun_prop
  have hs (x) (r : ℝ) (u) : q x (r • u) = r^2 * q x u := by
    unfold q
    rw [Q_smul,N_smul]
    ring
  rw [he]
  apply null_of_ray_unique volume isClosed_frontier.measurableSet
  intro x a b ha hab hax hbx
  obtain ⟨u,hu,hq⟩ := (frontier_quadratic q hc hs hax).2
  have hq' := (frontier_quadratic q hc hs hbx).1 u
  unfold q at hq hq'
  have hp : 0 < Q (a • x) u := by
    rw [sub_eq_zero.mp hq]
    exact mul_pos (by positivity) (N_pos hu)
  exact (Q_strict ha hab hp).not_ge ((sub_nonpos.mp hq').trans_eq (sub_eq_zero.mp hq).symm)

theorem lower (k : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    volume (frontier {x : Fin k × Fin ℓ → ℝ |
      RowLower (Matrix.of (fun i a => x (i,a)))}) = 0 := by
  let q := fun (x : Fin k × Fin ℓ → ℝ) (u : Fin k → ℝ) => (ℓ:ℝ)/4 * N u - Q x u
  have he : {x : Fin k × Fin ℓ → ℝ | RowLower (Matrix.of (fun i a => x (i,a)))} =
      {x | ∀ u, q x u ≤ 0} := by
    ext x
    simp only [RowLower,Matrix.of_apply,q,Q,N,sub_nonpos,Set.mem_ofPred_eq]
  have hc : Continuous (Function.uncurry q) := by unfold q Function.uncurry Q N; fun_prop
  have hs (x) (r : ℝ) (u) : q x (r • u) = r^2 * q x u := by
    unfold q
    rw [Q_smul,N_smul]
    ring
  rw [he]
  apply null_of_ray_unique volume isClosed_frontier.measurableSet
  intro x a b ha hab hax hbx
  obtain ⟨u,hu,hq⟩ := (frontier_quadratic q hc hs hbx).2
  have hq' := (frontier_quadratic q hc hs hax).1 u
  unfold q at hq hq'
  have hp : 0 < Q (b • x) u := by
    rw [← sub_eq_zero.mp hq]
    exact mul_pos (by positivity) (N_pos hu)
  exact (Q_strict ha hab hp).not_ge ((sub_eq_zero.mp hq).symm.trans_le (sub_nonpos.mp hq'))

end RowBoundary

/-- Null boundary in row-major Lebesgue coordinates. -/
theorem rowDomain_boundary {k ℓ : ℕ} (hℓ : 0 < ℓ) :
    volume (frontier {x : Fin k × Fin ℓ → ℝ |
      Matrix.of (fun i a => x (i,a)) ∈ rowDomain k ℓ}) = 0 := by
  let U := {x : Fin k × Fin ℓ → ℝ | RowBound (Matrix.of (fun i a => x (i,a)))}
  let L := {x : Fin k × Fin ℓ → ℝ | RowLower (Matrix.of (fun i a => x (i,a)))}
  change volume (frontier (U ∩ L)) = 0
  apply measure_mono_null ((frontier_inter_subset U L).trans
    (Set.union_subset_union (Set.inter_subset_left (t := closure L))
      (Set.inter_subset_right (s := closure U))))
  exact measure_union_null (RowBoundary.upper k hℓ) (RowBoundary.lower k hℓ)

end FiniteBorsuk.MatrixModel.Gauss
