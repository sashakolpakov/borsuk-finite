module

public import FiniteBorsuk.MatrixNoise

/-!
# Uniformity of the noisy readings

For s ≥ j fix one lift to level s of each reading at level j.
The fixed lift plus independent noise has fibers invariant under right
translation in the two source groups. Its image consists of precisely
the digits allowed by the grid. Haar invariance in the noise coordinate
then permits the actual chart reading to replace the fixed lift.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open Pivot.Mesh MeasureTheory Filter
open scoped Classical
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] baseMetric baseMeas stateMetric stateMeas residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

variable {k ℓ b j s : ℕ}

theorem noise_mul (j s : ℕ) (u v : Base k ℓ) :
    (noise j (u*v)).val s = (noise j u).val s + (noise j v).val s := by
  funext a
  simp only [noise_val, map_mul, Point.mul_Z, Matrix.add_apply, mul_add, Pi.add_apply]

private theorem noise_red (hs : j ≤ s) (u : Base k ℓ) (a : Axis k ℓ) :
    red hs ((noise j u).val s a) = 0 := by
  refine ((noise j u).prop j s hs a).trans ?_
  simp only [noise_val, ZMod.natCast_self, zero_mul]

private theorem record_red (hs : j ≤ s) (z : Axis k ℓ → ℤ) (a : Axis k ℓ) :
    red hs (record s z a) = record j z a :=
  (integerPoint z).prop j s hs a

private theorem has_noise (hs : j ≤ s) {t v : Digits k ℓ s}
    (ht : ∀ a, red hs (t a) = red hs (v a)) :
    ∃ w : Base k ℓ, t = v + (noise j w).val s := by
  obtain ⟨x,rfl⟩ := record_surjective s t
  obtain ⟨y,rfl⟩ := record_surjective s v
  have he : record j x = record j y := by
    funext a
    simpa only [record_red] using ht a
  choose z hz using (record_eq j x y).mp he
  let Z : Matrix (Fin k) (Fin ℓ) (ZMod s.factorial) := Matrix.of fun i a => z (i,a)
  obtain ⟨w,hw⟩ := onto (k := k) (b := ℓ) s (⟨Z,0,0⟩ : Level k ℓ s)
  refine ⟨w, ?_⟩
  funext a
  simp only [record, Pi.add_apply, noise_val, hw, Z, Matrix.of_apply]
  have h := congrArg (fun t : ℤ => (t : ZMod s.factorial)) (hz a)
  push_cast at h
  exact sub_eq_iff_eq_add'.mp h

private def fixedLift (s : ℕ) (t : Digits k ℓ j) : Digits k ℓ s :=
  record s (record_surjective j t).choose

private theorem fixedLift_red (hs : j ≤ s) (t : Digits k ℓ j) (a : Axis k ℓ) :
    red hs (fixedLift s t a) = t a := by
  rw [fixedLift, record_red hs, (record_surjective j t).choose_spec]

namespace Layout

variable (D : Layout k ℓ b)

private def auxRead (j s : ℕ) (p : Base k b × Base k ℓ) : Digits k ℓ s :=
  fixedLift s (D.value j (project j p.1)) + (noise j p.2).val s

private theorem auxRead_cont (j s : ℕ) : Continuous (D.auxRead j s) := by
  let proj (p : Base k b × Base k ℓ) := (project j p.1, project s p.2)
  let f (q : Level k b j × Level k ℓ s) : Digits k ℓ s :=
    fixedLift s (D.value j q.1) + (fun a => (j.factorial : ZMod s.factorial) * q.2.Z a.1 a.2)
  have hp : Continuous proj :=
    ((continuous_project j).comp continuous_fst).prodMk ((continuous_project s).comp continuous_snd)
  have hf : Continuous f := continuous_of_discreteTopology
  change Continuous (f ∘ proj)
  exact hf.comp hp

private theorem auxRead_red (hs : j ≤ s) (p : Base k b × Base k ℓ) (a : Axis k ℓ) :
    red hs (D.auxRead j s p a) = D.value j (project j p.1) a := by
  rw [auxRead, Pi.add_apply, map_add, fixedLift_red, noise_red, add_zero]

private theorem auxRead_trans (hs : j ≤ s) (p q : Base k b × Base k ℓ)
    (he : D.auxRead j s p = D.auxRead j s q) (z : Base k b × Base k ℓ) :
    D.auxRead j s (p*z) = D.auxRead j s (q*z) := by
  have ht : D.value j (project j p.1) = D.value j (project j q.1) := by
    funext a
    rw [← D.auxRead_red hs p a, ← D.auxRead_red hs q a, he]
  unfold auxRead at he
  rw [ht] at he
  have hn := add_left_cancel he
  simp only [auxRead, Prod.fst_mul, Prod.snd_mul, map_mul, D.value_trans ht, noise_mul, hn]

private theorem auxRead_image {A : Domain k ℓ} (hA : A.residues = D.residues)
    (hs : j ≤ s) (t : Digits k ℓ s) :
    t ∈ A.allowed j s ↔ ∃ p : Base k b × Base k ℓ, D.auxRead j s p = t := by
  simp only [Domain.allowed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z,rfl,hz⟩
    obtain ⟨g,hg⟩ := ((D.encoder hA).image j _).mp hz
    change D.value j (project j g) = record j z at hg
    have he (a : Axis k ℓ) : red hs (record s z a) =
        red hs (fixedLift s (D.value j (project j g)) a) := by
      rw [record_red, fixedLift_red, hg]
    obtain ⟨u,hu⟩ := has_noise hs he
    exact ⟨(g,u),hu.symm⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨z,hz⟩ := record_surjective s (D.auxRead j s p)
    refine ⟨z,hz,((D.encoder hA).image j _).mpr ⟨p.1,?_⟩⟩
    change D.value j (project j p.1) = record j z
    funext a
    rw [← D.auxRead_red hs p a, ← hz, record_red]

/-- The noisy readings have the uniform probability law on the full set
of admitted lifts at every finer factorial level. -/
theorem integral_noisy {A : Domain k ℓ} (hA : A.residues = D.residues)
    (hs : j ≤ s) (f : Digits k ℓ s → ℝ) :
    (∫ p, f ((D.noisy j p.1 p.2).val s) ∂(law k b).prod (law k ℓ)) =
      (∑ t ∈ A.allowed j s, f t) / (A.allowed j s).card := by
  refine Eq.trans ?_ (integral_reading ((law k b).prod (law k ℓ))
    (D.auxRead j s) (D.auxRead_cont j s) (D.auxRead_trans hs) _ (D.auxRead_image hA hs) f)
  have hf : Continuous f := continuous_of_discreteTopology
  have hc : Continuous (fun p : Base k b × Base k ℓ => f ((D.noisy j p.1 p.2).val s)) :=
    hf.comp ((continuous_apply s).comp (continuous_subtype_val.comp (D.continuous_noisy j)))
  have ha : Continuous (fun p => f (D.auxRead j s p)) := hf.comp (D.auxRead_cont j s)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod _ (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have he (a : Axis k ℓ) : red hs (D.value s (project s g) a) =
      red hs (fixedLift s (D.value j (project j g)) a) := by
    rw [fixedLift_red]
    exact (D.reading g).prop j s hs a
  obtain ⟨u,hu⟩ := has_noise hs he
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := law k ℓ) (fun v => f (D.auxRead j s (g,v))) u)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change f (D.value s (project s g) + (noise j v).val s) =
    f (fixedLift s (D.value j (project j g)) + (noise j (u*v)).val s)
  rw [hu, noise_mul, add_assoc]

end Layout

end FiniteBorsuk.MatrixModel.Split
