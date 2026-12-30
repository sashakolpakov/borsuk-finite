import FiniteBorsuk.HeightGate

/-! Energy bound for the thinned function on a fine patch. -/

noncomputable section
open Set Metric MeasureTheory Configuration PointCount SieveData Scales
open scoped Classical
namespace FiniteBorsuk.Height.Thin
variable {i : ℕ} (x : Space) (p : Mass (i+1)) (f : Space → ℝ)

theorem integrable_patch {g : Space → ℝ} (mg : Measurable g) (b : ℝ)
    (h : ∀ z, g z ∈ Icc 0 b) : IntegrableOn g (finePatch i x) := by
  have : IsFiniteMeasure (volume.restrict (finePatch i x)) :=
    isFiniteMeasure_restrict.mpr (patch_finite _ _)
  exact Integrable.of_bound mg.aestronglyMeasurable b (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h z).1]
    exact (h z).2)

theorem actual_range (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) (z : Space) :
    actual x p f z ∈ Icc (0:ℝ) 1 := by
  have h := actual_le x p f (fun z => (hf z).1) z
  exact ⟨h.1,h.2.trans (hf z).2⟩

theorem actual_integrable (mf : Measurable f) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    Integrable (actual x p f) := by
  have hi := integrable_patch x (i := i) (actual_meas x p f mf) 1 (actual_range x p f hf)
  have hi' := hi.integrable_indicator (patch_meas _ _)
  simpa only [actual,indicator_indicator,inter_self] using hi'

theorem total_match (mf : Measurable f) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (mass : ∀ u, p.val u = ∫ z in sideBox (i+1) u, f z) :
    (∫ z, actual x p f z) = ∫ z in finePatch i x, averaged x p z := by
  have ho : ∀ z, z ∉ finePatch i x → actual x p f z = 0 :=
    fun _ hz => indicator_of_notMem hz _
  have den := actual_integrable x p f mf hf
  have av := integrable_patch x (i := i) (averaged_meas x p) epsilon (averaged_le x p)
  have dis : PairwiseDisjoint (↑(patchIds i x) : Set Index) (sideBox (i+1)) :=
    fun _ _ _ _ h => box_disjoint (invR_pos _) h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,finePatch,
    integral_biUnion_finset _ (fun _ _ => side_measurable _ _) dis
      (fun _ _ => den.integrableOn),
    integral_biUnion_finset _ (fun _ _ => side_measurable _ _) dis
      (fun u hu => av.mono_set (subset_biUnion_of_mem hu))]
  exact Finset.sum_congr rfl (cell_match x p f mass)

theorem energy (mf : Measurable f) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (mass : ∀ u, p.val u = ∫ z in sideBox (i+1) u, f z) :
    (∫ z, (actual x p f z)^2) ≤ 4*epsilon*(s i:ℝ)^9 := by
  have a := actual_range x p f hf
  have le (z : Space) : (actual x p f z)^2 ≤ actual x p f z := by
    rw [sq]
    exact mul_le_of_le_one_left (a z).1 (a z).2
  have pos (z : Space) := sq_nonneg (actual x p f z)
  have hi := actual_integrable x p f mf hf
  have hi₂ : Integrable (fun z => (actual x p f z)^2) :=
    hi.mono' ((actual_meas x p f mf).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        change ‖actual x p f z ^ 2‖ ≤ actual x p f z
        rw [Real.norm_eq_abs,abs_of_nonneg (pos z)]
        exact le _)
  have av := integrable_patch x (i := i) (averaged_meas x p) epsilon (averaged_le x p)
  apply le_trans (integral_mono hi₂ hi le)
  rw [total_match x p f mf hf mass]
  have : IsFiniteMeasure (volume.restrict (finePatch i x)) :=
    isFiniteMeasure_restrict.mpr (patch_finite _ _)
  apply le_trans (integral_mono av (integrable_const epsilon) (fun z => (averaged_le x p z).2))
  rw [setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (patch_volume i x) eps_pos.le).trans_eq (by ring)

end FiniteBorsuk.Height.Thin
