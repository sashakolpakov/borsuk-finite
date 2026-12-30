import FiniteBorsuk.RealSharpLimits

/-! Unmarked empirical measures. No particular cylinder, or even a
congruence condition, is needed for the first Fourier limit. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped Classical
namespace FiniteBorsuk.RealSharp.System.Series
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]
attribute [local instance] primeFact ambientMetric ambientMeas

/-- The ambient grid is any finite set of integer coordinates lying
in [-N,N]. The selected vectors need only avoid dot product zero. -/
structure Sample where
  N : ℕ
  pos : 0 < N
  S : Finset ℤ
  box : ∀ i ∈ S, |(i:ℝ)| ≤ N
  selected : Finset (Fin d → S)
  avoid : ∀ x ∈ selected, ∀ y ∈ selected, (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0

namespace Sample

variable (A : Sample)

def point (x : Fin d → A.S) : Ambient :=
  (fun i => ⟨((x i : ℤ):ℝ)/A.N,by
    apply abs_le.mp
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg A.N : (0 : ℝ) ≤ A.N)]
    exact (div_le_one (Nat.cast_pos.mpr A.pos)).mpr (A.box _ (x i).prop)⟩,
    fun i => ((x i : ℤ):ScalarRing))

theorem wave_point (x y : Fin d → A.S) (z : Param) :
    wave z (A.point x) (A.point y) = Sampling.phase (position A.N z) x y := by
  let k : ℤ := ∑ i, (x i : ℤ) * (y i : ℤ)
  have hη : (A.point x).2 ⬝ᵥ (A.point y).2 = (k : ScalarRing) := by
    simp only [dotProduct, point,k,Int.cast_sum,Int.cast_mul]
  have hr : realPart (A.point x) ⬝ᵥ realPart (A.point y) = (k:ℝ)/(A.N:ℝ)^2 := by
    simp only [dotProduct,realPart,point,div_mul_div_comm,← Finset.sum_div,
      k,Int.cast_sum,Int.cast_mul,sq]
  rw [wave,hη,hr,integral_argument,← Complex.exp_add,Sampling.phase,position,RealTransfer.Arc.point]
  change Complex.exp _ = Complex.exp (_ * (k : ℂ))
  congr 1
  push_cast
  ring

def empirical (C : ℝ) : FiniteMeasure Ambient :=
  ⟨ENNReal.ofReal (C / (A.N:ℝ)^d) •
    (Measure.count.restrict (A.selected : Set (Fin d → A.S))).map A.point,
    by
      constructor
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Each selected vector has mass C/N^d, for example C=1/(ρ |D|). -/
theorem empirical_integral {C : ℝ} (hC : 0 ≤ C) (f : Ambient → ℂ) (hf : Measurable f) :
    (∫ x, f x ∂(A.empirical C : Measure Ambient)) =
      ((C / (A.N:ℝ)^d:ℝ):ℂ) * ∑ x ∈ A.selected, f (A.point x) := by
  change (∫ x, f x ∂(ENNReal.ofReal (C/(A.N:ℝ)^d) •
    (Measure.count.restrict (A.selected : Set (Fin d → A.S))).map A.point)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_map (measurable_of_countable A.point).aemeasurable hf.aestronglyMeasurable,
    setIntegral_finset _ (f:=fun x => f (A.point x)) Integrable.of_finite]
  simp [measureReal_def,Complex.real_smul]

def weights (C : ℝ) (x : Fin d → A.S) : ℂ := if x ∈ A.selected then C else 0

theorem weights_bound {C : ℝ} (hC : 0 ≤ C) (x) : ‖A.weights C x‖ ≤ C := by
  unfold weights
  split <;> simp [abs_of_nonneg hC,hC]

theorem support (C : ℝ) (x y) (hx : A.weights C x ≠ 0) (hy : A.weights C y ≠ 0) :
    (∑ i, (x i : ℤ) * (y i : ℤ) : ℤ) ≠ 0 :=
  A.avoid x (by by_contra h;exact hx (ite_eq_right h)) y
    (by by_contra h; exact hy (ite_eq_right h))

theorem empirical_weight {C : ℝ} (hC : 0 ≤ C) (f : Ambient → ℂ) (hf : Measurable f) :
    (∫ x, f x ∂(A.empirical C : Measure Ambient)) =
    (∑ x, A.weights C x * f (A.point x)) / (A.N:ℂ)^d := by
  have he : (∑ x, A.weights C x * f (A.point x)) =
      ∑ x ∈ A.selected, A.weights C x * f (A.point x) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [weights,hx]
  rw [A.empirical_integral hC _ hf,he,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [weights,if_pos hx,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

omit [Dimension] in
private theorem weighted_bilinear {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsFiniteMeasure P]
    (p : I → X) (v : I → ℂ) (H : ℂ)
    (hs : ∀ f : X → ℂ, Measurable f →
      (∫ x, f x ∂P) = (∑ i, v i * f (p i)) / H)
    (F : X → X → ℂ)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ x y, ‖F x y‖ ≤ 1) :
    (∫ x, F x.1 x.2 ∂P.prod P) =
    (∑ i, ∑ j, v i * v j * F (p i) (p j)) / (H * H) := by
  have hi : Integrable (Function.uncurry F) (P.prod P) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun a => hb a.1 a.2)
  have ht : Measurable (fun x => ∫ y, F x y ∂P) :=
    (hm.stronglyMeasurable.integral_prod_right (f:=F) (ν:=P)).measurable
  have hu (x) : Measurable (F x) :=
    hm.comp ((measurable_const (a:=x)).prodMk measurable_id)
  have he : (∫ x, F x.1 x.2 ∂P.prod P) = ∫ x, ∫ y, F x y ∂P ∂P :=
    integral_prod (Function.uncurry F) hi
  rw [he,hs _ ht,← div_div]
  refine congrArg (fun n : ℂ => n/H) ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs _ (hu (p i)),← mul_div_assoc,Finset.mul_sum]
  refine congrArg (fun n : ℂ => n/H) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

theorem empirical_kernel {C : ℝ} (hC : 0 ≤ C) (z : Param) :
    kernel (A.empirical C) z = Arc.boxSum A.N (A.weights C) (position A.N z) := by
  have h := weighted_bilinear (A.empirical C : Measure Ambient) A.point
    (A.weights C) ((A.N:ℂ)^d) (A.empirical_weight hC) (wave z) (wave_continuous z).measurable
    (fun x y => (wave_norm z x y).le)
  rw [kernel,h,Arc.boxSum,mul_comm 2 d,pow_mul,sq]
  simp_rw [A.wave_point]

end Sample

end FiniteBorsuk.RealSharp.System.Series
