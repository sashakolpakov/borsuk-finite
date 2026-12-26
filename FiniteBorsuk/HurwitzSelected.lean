module

public import FiniteBorsuk.HurwitzDissection

/-!
# From lattice lists to a spectral integral

The list is injective as a list of lattice vectors. No injectivity on
projective lines is needed. The selected list may be empty and the
normalization uses the size of the whole list, not the selected part.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Arc
open MeasureTheory UnitAddTorus Real
open scoped Quaternion RealInnerProductSpace Classical

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {s : Finset ℤ} {N n : ℕ} {ι : Type*}

def index (z : ℍ) : Fin 4 → ℤ := fun j => ⌊entries z j⌋

lemma index_cast {z : ℍ} (hz : z ∈ L) (j) : (index z j : ℝ) = entries z j := by
  obtain ⟨a,b,c,d,rfl⟩ := hz
  fin_cases j <;> simp [index,entries]

lemma index_ne {z : ℍ} (hz : z ∈ L) (h : z ≠ 0) : index z ≠ 0 := by
  intro he
  apply h
  have h0 (i) : entries z i = 0 := by rw [← index_cast hz,he]; simp
  exact QuaternionAlgebra.ext (h0 0) (h0 1) (h0 2) (h0 3)

lemma star_L {x : ℍ} (hx : x ∈ L) : star x ∈ L := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  exact ⟨a,-b,-c,-d,by ext <;> simp⟩

lemma form_mem (x y : Fin n → Fin 4 → s) :
    Chart.form (vector x) (vector y) ∈ L :=
  L.sum_mem fun _ _ => L.mul_mem (star_L (latticePoint_mem _)) (latticePoint_mem _)

def integerForm (v : ι → Fin n → Fin 4 → s) (i j : ι) :=
  index (Chart.form (vector (v i)) (vector (v j)))

lemma detects (v : ι → Fin n → Fin 4 → s) (i j : ι)
    (h : Chart.form (vector (v i)) (vector (v j)) ≠ 0) : integerForm v i j ≠ 0 :=
  index_ne (form_mem _ _) h

lemma exp_character {z : ℍ} (hz : z ∈ L) (θ : Arch) :
    Complex.exp (2 * (π:ℂ) * Complex.I * ⟪e.symm θ,z⟫) =
      mFourier (index z) (project θ) := by
  have hp : ⟪e.symm θ,z⟫ = ∑ j, θ j * entries z j := by
    rw [Fin.sum_univ_four, Quaternion.inner_def, Quaternion.re_mul]
    simp [entries,e]
  rw [hp,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  change _ = ∏ j, fourier (index z j) (θ j : UnitAddCircle)
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← index_cast hz j,fourier_coe_apply]
  push_cast
  congr 1
  ring

lemma sum_selected (v : ι → Fin n → Fin 4 → s) (hv : Function.Injective v)
    (T : Finset ι) (θ : Arch) :
    (∑ x ∈ T.image v, ∑ y ∈ T.image v, latticePhase (e.symm θ) x y) =
      Torus.exponentialSum (integerForm v) T (project θ) := by
  rw [Torus.exponentialSum,Finset.sum_product,Finset.sum_image hv.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_image hv.injOn]
  exact Finset.sum_congr rfl fun j _ => exp_character (form_mem _ _) θ

def coefficients (N m : ℕ) (v : ι → Fin n → Fin 4 → s) (T : Finset ι)
    (x : Fin n → Fin 4 → s) : ℂ :=
  if x ∈ T.image v then (N:ℂ)^(4*n) / m else 0

lemma coefficients_bound {m : ℕ} {B : ℝ} (hB : 0 ≤ B) (hm : (N:ℝ)^(4*n) / m ≤ B)
    (v : ι → Fin n → Fin 4 → s) (T : Finset ι) (x) : ‖coefficients N m v T x‖ ≤ B := by
  unfold coefficients
  split
  · rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]; exact hm
  · rwa [norm_zero]

lemma sum_eq (hN : 0 < N) (m : ℕ) (v : ι → Fin n → Fin 4 → s) (hv : Function.Injective v)
    (T : Finset ι) (θ : Arch) :
    boxSum N (coefficients N m v T) (coefficients N m v T) (e.symm θ) =
      Torus.exponentialSum (integerForm v) T (project θ) / (m:ℂ)^2 := by
  let u := coefficients N m v T
  let X := T.image v
  let c := (N:ℂ)^(4*n) / m
  have he : (∑ x, ∑ y, u x * u y * latticePhase (e.symm θ) x y) =
      (c*c) * ∑ x ∈ X, ∑ y ∈ X, latticePhase (e.symm θ) x y := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ X)
      (f := fun x => ∑ y, u x * u y * latticePhase (e.symm θ) x y)
      (fun x _ hx => by simp [u,coefficients,show x ∉ T.image v from hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ X)
      (f := fun y => u x * u y * latticePhase (e.symm θ) x y)
      (fun y _ hy => by simp [u,coefficients,show y ∉ T.image v from hy])]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [u,coefficients,ite_eq_left (show x ∈ T.image v from hx),
      ite_eq_left (show y ∈ T.image v from hy),c]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [boxSum,he,← sum_selected v hv]
  unfold c X
  rw [div_mul_div_comm,← pow_add,show 4*n+4*n=8*n by omega,← sq]
  by_cases hm : (m:ℂ) = 0
  · simp [hm]
  field_simp

def arcPoint (N : ℕ) (z : Frequency × Arch) : UnitAddTorus (Fin 4) :=
  project (point N z.1 z.2)

/-- The empirical scalar kernel at a spectral point. -/
def selected (N m : ℕ) (v : ι → Fin n → Fin 4 → s) (T : Finset ι)
    (z : Frequency × Arch) : ℝ :=
  (Torus.exponentialSum (integerForm v) T (arcPoint N z)).re / (m:ℝ)^2

lemma selected_measurable (N m : ℕ) (v : ι → Fin n → Fin 4 → s) (T : Finset ι) :
    Measurable (selected N m v T) := by
  have hc : Continuous (Torus.exponentialSum (integerForm v) T) :=
    continuous_finsetSum _ (fun p _ => (mFourier _).continuous)
  apply measurable_from_prod_countable_right
  intro i
  exact ((Complex.continuous_re.comp (hc.comp (project_continuous.comp
    (point_continuous N i)))).div_const _).measurable

theorem selected_bound (hN : 0 < N) {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hm : (N:ℝ)^(4*n) / m ≤ B) (hs : ∀ k ∈ s, |(k:ℝ)| ≤ N)
    (v : ι → Fin n → Fin 4 → s) (hv : Function.Injective v) (T : Finset ι)
    (z : Frequency × Arch) :
    ‖mask N z * selected N m v T z‖ ≤
      frequencies.minorArcBound (Real.sqrt (minorConstant n B)) n z := by
  have hu := coefficients_bound hB hm v T
  have h := masked_minor hN hs _ _ hu hu z
  rw [sum_eq hN m v hv] at h
  have hre (x : ℂ) : (x / (m:ℂ)^2).re = x.re / (m:ℝ)^2 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
  rw [hre] at h
  exact h

theorem selected_integrable (hn : 5 ≤ n) (hN : 0 < N)
    (hs : ∀ k ∈ s, |(k:ℝ)| ≤ N)
    (m : ℕ) (v : ι → Fin n → Fin 4 → s) (hv : Function.Injective v)
    (T : Finset ι) :
    Integrable (fun z => mask N z * selected N m v T z) spectral := by
  let B := (N:ℝ)^(4*n) / m
  refine (frequencies.minor_integrable hn (Real.sqrt (minorConstant n B))).mono' ?_ ?_
  · exact ((mask_measurable N).mul (selected_measurable N m v T)).aestronglyMeasurable
  exact Filter.Eventually.of_forall
    (selected_bound hN (by unfold B; positivity) (le_refl B) hs v hv T)

theorem selected_dissection (hn : 5 ≤ n) (hN : 5 ≤ N)
    (hs : ∀ k ∈ s, |(k:ℝ)| ≤ N)
    (m : ℕ) (v : ι → Fin n → Fin 4 → s) (hv : Function.Injective v)
    (T : Finset ι) :
    (∫ z, mask N z * selected N m v T z ∂spectral) =
      ((N:ℝ)^8 / (m:ℝ)^2) * ∫ θ : UnitAddTorus (Fin 4),
        (Torus.exponentialSum (integerForm v) T θ).re := by
  have hc : Continuous (Torus.exponentialSum (integerForm v) T) :=
    continuous_finsetSum _ (fun p _ => (mFourier _).continuous)
  let f (θ : UnitAddTorus (Fin 4)) :=
    (Torus.exponentialSum (integerForm v) T θ).re / (m:ℝ)^2
  have hf : Continuous f := (Complex.continuous_re.comp hc).div_const _
  rw [dissection hN hf _ (selected_integrable hn (by omega) hs m v hv T)
    (fun i t => by rw [smul_eq_mul]; rfl)]
  unfold f
  rw [integral_div,smul_eq_mul]
  ring

end FiniteBorsuk.Hurwitz.Arc
