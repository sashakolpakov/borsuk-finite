import FiniteBorsuk.HeightEnergy
import FiniteBorsuk.HeightArcCubes

/-! Identify the fine boxes used to define the densities with the cells
of the Fourier estimate. Their disjointness includes all boundary points. -/

noncomputable section
open Set MeasureTheory Metric PointCount Scales
open scoped Classical
namespace FiniteBorsuk.Height.Thin
open HeightArc.Smooth

def grid (i : ℕ) (x : Space) : Grid x (s i) (r (i+1)) where
  cells := (patchIds i x).image (corner (invR (i+1)))
  pos := r_pos _
  disjoint := by
    intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    exact box_disjoint (invR_pos (i+1)) (fun e => h (congrArg _ e))
  inside := by
    intro a ha z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [radius,show (101/100:ℝ) = 1.01 by norm_num]
    exact patch_enlarged _ _ (mem_iUnion₂.mpr ⟨u,hu,hz⟩)

variable {i : ℕ} (x : Space) (p : Mass (i+1)) (f : Space → ℝ)

theorem region : (grid i x).region = finePatch i x := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    exact mem_iUnion₂.mpr ⟨u,hu,hz⟩
  intro hz
  obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hu,hz⟩

def complexify (u : Space → ℝ) := fun z => (u z : ℂ)

theorem on_grid (mf : Measurable f) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    OnGrid (grid i x) (complexify (actual x p f)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (actual_meas x p f mf),⟨1,fun z => ?_⟩,fun z hz => ?_⟩
  · rw [complexify,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (actual_range x p f hf z).1]
    exact (actual_range x p f hf z).2
  rw [region] at hz
  rw [complexify,actual,indicator_of_notMem hz,Complex.ofReal_zero]

theorem is_mean (mass : ∀ u, p.val u = ∫ z in sideBox (i+1) u, f z) :
    Projected (grid i x) (complexify (actual x p f)) (complexify (averaged x p)) := by
  constructor
  · intro z hz
    rw [region] at hz
    rw [complexify,averaged,indicator_of_notMem hz,Complex.ofReal_zero]
  intro a ha z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  have hn : ((r (i+1):ℝ):ℂ) ≠ 0 := by exact_mod_cast (r_pos (i+1)).ne'
  change (averaged x p z : ℂ) =
    (∫ w in sideBox (i+1) u, (actual x p f w : ℂ)) / ((r (i+1):ℝ):ℂ)^9
  rw [integral_complex_ofReal,cell_match x p f mass u hu,
    setIntegral_congr_fun (side_measurable _ _) (fun _ hw => averaged_cell x p hu hw),
    averaged_cell x p hu hz,setIntegral_const,side_measure,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,eq_div_iff (pow_ne_zero _ hn),mul_comm]

theorem norm_bound (mf : Measurable f) (hf : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (mass : ∀ u, p.val u = ∫ z in sideBox (i+1) u, f z) :
    lpNorm (complexify (actual x p f)) 2 volume ^ 2 ≤ 4*epsilon*(s i:ℝ)^9 := by
  rw [norm_sq (on_grid x p f mf hf).measurable.aestronglyMeasurable]
  simp only [complexify,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact energy x p f mf hf mass

end FiniteBorsuk.Height.Thin
