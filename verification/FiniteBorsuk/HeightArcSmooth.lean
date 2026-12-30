module

public import FiniteBorsuk.HeightArcSlices

/-!
The fixed-a,c estimate in Section 7.2, with Jacobian 1/√(ac).
First integrate out u,v. The remaining seven-dimensional operator
uses the smaller of Plancherel and the support volume.
-/
@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped RealInnerProductSpace ENNReal Classical
namespace FiniteBorsuk.HeightArc.Smooth
open RealTransfer

def radius (s : ℝ) := 101 / 100 * s

theorem volume_seven {s : ℝ} (hs : 0 < s) :
    volume.real (closedBall (0 : E) (radius s)) ≤ 6*s^7 := by
  have hd : Module.finrank ℝ E = 7 := by simp [E]
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k:=3) hd, hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, radius, ENNReal.toReal_ofReal (by positivity)]
  rw [show Nat.doubleFactorial 7 = 105 by decide, ENNReal.toReal_ofReal (by positivity)]
  have hi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 3
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hi (pow_nonneg hs.le 7),pow_nonneg hs.le 7]

private theorem cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ≤ lpNorm a 2 μ * lpNorm b 2 μ := by
  simp only [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp) ha.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hb.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using
    integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (f := a) (g := b) (μ := μ) (by simpa using ha) (by simpa using hb)

private theorem l1_bound {F : E → ℂ} {r : ℝ} (h : MemLp F 2)
    (hz : ∀ z ∉ closedBall (0:E) r, F z = 0) :
    (∫ z, ‖F z‖) ≤ lpNorm F 2 volume * Real.sqrt (volume.real (closedBall (0:E) r)) := by
  let D := closedBall (0:E) r
  let I := D.indicator (fun _ => (1:ℂ))
  have hI : MemLp I 2 := memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet
    (1:ℂ) (Or.inr measure_closedBall_lt_top.ne)
  have he (z : E) : ‖F z‖ * ‖I z‖ = ‖F z‖ := by
    by_cases hz' : z ∈ D
    · simp [I,hz']
    · simp [hz z hz']
  have hsq : lpNorm I 2 volume = Real.sqrt (volume.real D) := by
    rw [← Real.sqrt_sq lpNorm_nonneg, norm_sq hI.aestronglyMeasurable]
    have eq (z : E) : ‖I z‖^2 = D.indicator (fun _ => (1:ℝ)) z := by
      by_cases h : z ∈ D <;> simp [I,h]
    simp_rw [eq]
    exact congrArg Real.sqrt (integral_indicator_one (show MeasurableSet D from measurableSet_closedBall))
  simpa only [he,hsq] using cs h hI

variable {f g : Slice} {r s a c : ℝ}

theorem Supported.transform (h : Supported r f) (c t : ℝ) :
    Integrable (signal f c t) ∧ MemLp (signal f c t) 2 ∧
      ∀ z ∉ closedBall (0:E) r, signal f c t z = 0 := by
  have hm : Measurable (signal f c t) :=
    (h.signal_measurable c).comp (measurable_id.prodMk measurable_const)
  obtain ⟨b,hb⟩ := h.bounded
  have hz (z : E) (h' : z ∉ closedBall (0:E) r) : signal f c t z = 0 := by
    simp only [signal, h.zero z _ (Or.inl h'), mul_zero, integral_zero]
  have H (z : E) : ‖signal f c t z‖ ≤ b * volume.real (Icc (-r) r) := by
    have m : Measurable (f z) := h.measurable.comp (measurable_const.prodMk measurable_id)
    refine (limited (μ:=volume) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
      (f:=fun u => osc (c*t*u)*f z u) ?_ ?_ ?_).2
    · unfold osc
      apply Measurable.aestronglyMeasurable
      fun_prop
    · intro u
      rw [norm_mul,osc_unit,one_mul]
      exact hb _ _
    · intro u hu
      rw [h.zero _ _ (Or.inr hu),mul_zero]
  refine ⟨(limited measurableSet_closedBall measure_closedBall_lt_top.ne
    hm.aestronglyMeasurable H hz).1,?_,hz⟩
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine (limited (D:=closedBall (0:E) r) measurableSet_closedBall measure_closedBall_lt_top.ne
    (hm.norm.pow_const 2).aestronglyMeasurable (b:=(b*volume.real (Icc (-r) r))^2) ?_ ?_).1
  · intro z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (H z) _
  · intro z h'
    simp [hz z h']

def fixed (f g : Slice) (a c t : ℝ) :=
  ∫ y, ∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) *
    signal f c t x * signal g a t y


/-- Expanding the separated transforms recovers the original phase
in the (a,u,z), (v,c,y) coordinates without a Jacobian. -/
theorem fixed_expand (f g : Slice) (a c t : ℝ) :
    fixed f g a c t =
      ∫ y : E, ∫ z : E, ∫ u : ℝ, ∫ v : ℝ, osc (t*(a*v+c*u+⟪z,y⟫)) *
        f z u * g y v := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [signal]
  rw [mul_assoc,← integral_mul_const,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← mul_assoc,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have eq : osc (t*(a*v+c*u+⟪z,y⟫)) = Complex.exp (2 * Real.pi * Complex.I * t * ⟪z,y⟫) *
      osc (c*t*u) * osc (a*t*v) := by
    unfold osc
    rw [← Complex.exp_add,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [eq]
  ring

theorem fixed_measurable (hf : Supported r f) (hg : Supported r g) (a c : ℝ) :
    Measurable (fixed f g a c) := by
  let G := fun (p : ℝ × E) (x : E) => Complex.exp (2 * Real.pi * Complex.I *
    p.1 * ⟪x, p.2⟫) * signal f c p.1 x * signal g a p.1 p.2
  have hm : Measurable (Function.uncurry G) := by
    refine (Measurable.mul (Measurable.mul ?_ ?_) ?_)
    · fun_prop
    · exact (hf.signal_measurable c).comp (f:=fun p : (ℝ × E) × E => (p.2,p.1.1)) (by fun_prop)
    · exact (hg.signal_measurable a).comp (f:=fun p : (ℝ × E) × E => (p.1.2,p.1.1)) (by fun_prop)
  exact ((hm.stronglyMeasurable.integral_prod_right (f:=G) (ν:=volume)).integral_prod_right'
    (ν:=volume)).measurable

private theorem fixed_low (hf : Supported r f) (hg : Supported r g) (a c t : ℝ) :
    ‖fixed f g a c t‖ ≤ volume.real (closedBall (0:E) r) *
      lpNorm (signal f c t) 2 volume * lpNorm (signal g a t) 2 volume := by
  obtain ⟨_,hF,eF⟩ := hf.transform c t
  obtain ⟨hj,hG,eG⟩ := hg.transform a t
  apply (norm_integral_le_integral_norm _).trans
  let B := ∫ z, ‖signal f c t z‖
  have b (y : E) :
      ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * t * ⟪x, y⟫) *
        signal f c t x * signal g a t y‖ ≤ B * ‖signal g a t y‖ := by
    apply (norm_integral_le_integral_norm _).trans
    have hw (x : E) : ‖Complex.exp (2 * Real.pi * Complex.I * t * ⟪x,y⟫)‖ = 1 := by
      simpa only [osc,Complex.ofReal_mul,mul_assoc] using osc_unit (t*⟪x,y⟫)
    simp only [norm_mul,hw,one_mul,integral_mul_const,B,le_refl]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (hj.norm.const_mul B) (Eventually.of_forall b)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul (l1_bound hF eF) (l1_bound hG eG)
    (by positivity) (mul_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))).trans ?_
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt measureReal_nonneg]
  exact le_of_eq (by ring)


/-- A weight can be estimated at each t using either support or
the transverse seven-dimensional Fourier transform. -/
def Accept (r : ℝ) (w : ℝ → ℝ) (C : ℝ) :=
  ∀ t, w t * volume.real (closedBall (0:E) r) ≤ C ∨
    (t ≠ 0 ∧ w t * |t| ^ ((-7:ℝ)/2) ≤ C)

def amp (f : Slice) (c t : ℝ) := Real.sqrt (energy f c t)

theorem Supported.amp_eq (h : Supported r f) (c t : ℝ) :
    amp f c t = lpNorm (signal f c t) 2 volume := by
  rw [amp,energy,← norm_sq (h.transform c t).1.aestronglyMeasurable,
    Real.sqrt_sq lpNorm_nonneg]

private theorem amp_estimate (h : Supported r f) (hc : 1/3 ≤ c) :
    MemLp (amp f c) 2 ∧
      lpNorm (amp f c) 2 volume ≤ Real.sqrt 3 * Real.sqrt (mass f) := by
  have hc' : 0 < c := by linarith
  have nn (t : ℝ) : 0 ≤ energy f c t := by unfold energy; positivity
  obtain ⟨hi,he⟩ := h.plancherel hc'
  have hm : AEStronglyMeasurable (amp f c) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have eq (t : ℝ) : (amp f c t)^2 = energy f c t := Real.sq_sqrt (nn _)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr (by simpa only [eq] using hi),?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (p:=2) (by norm_num) (by simp) hm]
  have enn (t : ℝ) : ‖amp f c t‖ = amp f c t := Real.norm_of_nonneg (Real.sqrt_nonneg _)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,enn,eq,he]
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hc').mpr (by linarith))
    (show 0 ≤ mass f by unfold mass; positivity)

private theorem fixed_bound (hf : Supported r f) (hg : Supported r g)
    (a c t : ℝ) {w : ℝ → ℝ} {C : ℝ} (hn : 0 ≤ w t) (hc : Accept r w C) :
    w t * ‖fixed f g a c t‖ ≤ C * (amp f c t * amp g a t) := by
  rw [hf.amp_eq,hg.amp_eq]
  have bound {b : ℝ}
      (h : ‖fixed f g a c t‖ ≤ b * lpNorm (signal f c t) 2 volume *
        lpNorm (signal g a t) 2 volume) (h' : w t * b ≤ C) :
      w t * ‖fixed f g a c t‖ ≤
        C * (lpNorm (signal f c t) 2 volume * lpNorm (signal g a t) 2 volume) := by
    refine (mul_le_mul_of_nonneg_left h hn).trans ?_
    rw [mul_assoc b,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (mul_nonneg lpNorm_nonneg lpNorm_nonneg)
  rcases hc t with hv | ⟨ht,hd⟩
  · exact bound (fixed_low hf hg a c t) hv
  · apply bound _ hd
    have h := bilinear_plancherel ht (hf.transform c t).1 (hf.transform c t).2.1
      (hg.transform a t).2.1
    simpa only [fixed,show Module.finrank ℝ E = 7 by simp [E],Nat.cast_ofNat] using h

theorem fixed_weighted (hf : Supported r f) (hg : Supported r g)
    (ha : 1/3 ≤ a) (hc : 1/3 ≤ c) {w : ℝ → ℝ} {C : ℝ}
    (hm : Measurable w) (hn : ∀ t, 0 ≤ w t) (hp : 0 ≤ C) (hw : Accept r w C) :
    Integrable (fun t => w t * ‖fixed f g a c t‖) ∧
      (∫ t, w t * ‖fixed f g a c t‖) ≤ 3*C*Real.sqrt (mass f)*Real.sqrt (mass g) := by
  obtain ⟨hF,hF'⟩ := amp_estimate hf hc
  obtain ⟨hG,hG'⟩ := amp_estimate hg ha
  have hi : Integrable (fun t => C * (amp f c t * amp g a t)) :=
    (hF.integrable_mul hG).const_mul C
  have H : Integrable (fun t => w t * ‖fixed f g a c t‖) := by
    refine hi.mono' (hm.mul (fixed_measurable hf hg a c).norm).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hn _) (norm_nonneg _))]
    exact fixed_bound hf hg a c t (hn t) hw
  refine ⟨H,(integral_mono H hi (fun t => fixed_bound hf hg a c t (hn t) hw)).trans ?_⟩
  rw [integral_const_mul]
  have hnorm : (∫ t, amp f c t * amp g a t) ≤
      lpNorm (amp f c) 2 volume * lpNorm (amp g a) 2 volume := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p:=2) (by norm_num) (by simp)
      hF.aestronglyMeasurable,lpNorm_eq_integral_norm_rpow_toReal (p:=2)
        (by norm_num) (by simp) hG.aestronglyMeasurable]
    have hz (f : Slice) (x t : ℝ) : ‖amp f x t‖ = amp f x t :=
      Real.norm_of_nonneg (Real.sqrt_nonneg _)
    simpa only [ENNReal.toReal_ofNat,hz,one_div] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (f:=amp f c) (g:=amp g a) (μ:=volume)
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        (by simpa using hF) (by simpa using hG)
  refine (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul hF' hG' lpNorm_nonneg
    (by positivity))) hp).trans ?_
  rw [mul_mul_mul_comm (Real.sqrt 3),← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact le_of_eq (by ring)

theorem tail_ok (r : ℝ) {W : ℝ} (hw : 0 < W) :
    Accept r ({t : ℝ | W < |t|}.indicator (fun _ => (1:ℝ))) (W ^ ((-7:ℝ)/2)) := by
  intro t
  by_cases h : W < |t|
  · right
    rw [Set.indicator_of_mem (show t ∈ {t : ℝ | W < |t|} from h),one_mul]
    exact ⟨abs_pos.mp (hw.trans h),Real.rpow_le_rpow_of_nonpos hw h.le (by norm_num)⟩
  · left
    rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | W < |t|} from h),zero_mul]
    positivity

theorem moment_ok (hs : 0 < s) :
    Accept (radius s) (fun t => |t|) (6*s^5) := by
  intro t
  by_cases h : |t| ≤ (s^2)⁻¹
  · left
    refine (mul_le_mul h (volume_seven hs) measureReal_nonneg (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  · right
    have ht := lt_of_not_ge h
    have pt := (show 0 < (s^2)⁻¹ by positivity).trans ht
    refine ⟨abs_pos.mp pt,?_⟩
    calc
      |t| * |t| ^ ((-7:ℝ)/2) = |t| ^ ((-5:ℝ)/2) := by
        rw [show ((-5:ℝ)/2) = 1+(-7:ℝ)/2 by norm_num,Real.rpow_add pt,Real.rpow_one]
      _ ≤ ((s^2)⁻¹) ^ ((-5:ℝ)/2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ht.le (by norm_num)
      _ = s^5 := by
        rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hs.le]
        norm_num [Real.rpow_neg hs.le]
      _ ≤ 6*s^5 := by linarith only [pow_pos hs 5]

end FiniteBorsuk.HeightArc.Smooth
