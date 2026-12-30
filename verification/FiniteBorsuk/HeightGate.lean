import FiniteBorsuk.HeightPatch

/-!
Thin the observed field on each fine cell by a constant depending
on its mean. The retained function has mean exactly ε or zero. Its
squared integral has the additional small factor ε needed to control
the error in replacing it by its fine-cell averages.
-/
noncomputable section
open Set Metric MeasureTheory Configuration PointCount SieveData Scales
open scoped Classical
namespace FiniteBorsuk.Height

def epsilon : ℝ := 1/1000000
theorem eps_pos : 0 < epsilon := by unfold epsilon; norm_num

def attenuation (d : ℝ) := if epsilon ≤ d then epsilon/d else 0
def target (d : ℝ) := if epsilon ≤ d then epsilon else 0

theorem atten_bounds (d : ℝ) : attenuation d ∈ Icc (0:ℝ) 1 := by
  have pos := eps_pos
  unfold attenuation
  split
  · rename_i h
    exact ⟨div_nonneg pos.le (pos.le.trans h),(div_le_one (pos.trans_le h)).mpr h⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem target_bounds (d : ℝ) : target d ∈ Icc (0:ℝ) epsilon := by
  unfold target
  split <;> simp [eps_pos.le]

theorem atten_identity (d : ℝ) : attenuation d * d = target d := by
  unfold attenuation target
  split
  · rename_i h
    exact div_mul_cancel₀ _ (eps_pos.trans_le h).ne'
  · rw [zero_mul]

theorem atten_meas : Measurable attenuation := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_const.div measurable_id) measurable_const

theorem target_meas : Measurable target :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

namespace Thin
variable {i : ℕ} (x : Space) (p : Mass (i+1)) (f : Space → ℝ)

def actual := (finePatch i x).indicator (fun z => attenuation (p.density z) * f z)
def averaged := (finePatch i x).indicator (fun z => target (p.density z))

theorem actual_meas (mf : Measurable f) : Measurable (actual x p f) :=
  ((atten_meas.comp p.measurable).mul mf).indicator (patch_meas _ _)

theorem averaged_meas : Measurable (averaged x p) :=
  (target_meas.comp p.measurable).indicator (patch_meas _ _)

theorem actual_le (nn : ∀ z, 0 ≤ f z) (z : Space) :
    actual x p f z ∈ Icc 0 (f z) := by
  rw [actual]
  by_cases h : z ∈ finePatch i x
  · rw [indicator_of_mem h]
    exact ⟨mul_nonneg (atten_bounds _).1 (nn z),
      mul_le_of_le_one_left (nn z) (atten_bounds _).2⟩
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,nn z⟩

theorem averaged_le (z : Space) : averaged x p z ∈ Icc 0 epsilon := by
  rw [averaged]
  by_cases h : z ∈ finePatch i x
  · rw [indicator_of_mem h]
    exact target_bounds _
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,eps_pos.le⟩

theorem actual_cell {u : Index} (hu : u ∈ patchIds i x)
    {z : Space} (hz : z ∈ sideBox (i+1) u) :
    actual x p f z = attenuation (p.val u / r (i+1)^9) * f z := by
  have h : z ∈ finePatch i x := patch_iff.mpr ((addr_iff.mp hz).symm ▸ hu)
  rw [actual,indicator_of_mem h,p.inside_eq hz]

theorem averaged_cell {u : Index} (hu : u ∈ patchIds i x)
    {z : Space} (hz : z ∈ sideBox (i+1) u) :
    averaged x p z = target (p.val u / r (i+1)^9) := by
  have h : z ∈ finePatch i x := patch_iff.mpr ((addr_iff.mp hz).symm ▸ hu)
  rw [averaged,indicator_of_mem h,p.inside_eq hz]

theorem cell_match (mass : ∀ u, p.val u = ∫ z in sideBox (i+1) u, f z)
    (u : Index) (hu : u ∈ patchIds i x) :
    (∫ z in sideBox (i+1) u, actual x p f z) =
      ∫ z in sideBox (i+1) u, averaged x p z := by
  rw [setIntegral_congr_fun (side_measurable _ _) (fun _ hz => actual_cell x p f hu hz),
    setIntegral_congr_fun (side_measurable _ _) (fun _ hz => averaged_cell x p hu hz),
    integral_const_mul,← mass,setIntegral_const,side_measure,smul_eq_mul,← atten_identity]
  have hn : 0 < (r (i+1):ℝ)^9 := pow_pos (r_pos _) _
  rw [mul_left_comm, mul_div_cancel₀ _ hn.ne']

end Thin
end FiniteBorsuk.Height
