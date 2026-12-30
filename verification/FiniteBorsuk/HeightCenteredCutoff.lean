import FiniteBorsuk.HeightIncidenceSlices
import FiniteBorsuk.HeightArcAverages
import FiniteBorsuk.HeightLocal
import FiniteBorsuk.HeightSurvival

/-!
# Comparing two real incidence integrals by a frequency cutoff

The near-frequency hypothesis is a uniform pointwise estimate linear
in |t|. Each far-frequency integral is controlled separately by the
two-ball Fourier bound.
-/

noncomputable section
open MeasureTheory Metric Set PointCount Scales
open scoped Classical RealInnerProductSpace
namespace FiniteBorsuk.Height.Centered
open HeightArc.Smooth

def cutoff (s : ℝ) := 10^10 / s^2

theorem cutoff_pos {s : ℝ} (hs : 0 < s) : 0 < cutoff s := by
  unfold cutoff
  positivity

private theorem cutoff_pow {s : ℝ} (hs : 0 < s) :
    (cutoff s)^((-7:ℝ)/2) = s^7 / 10^35 := by
  have h := cutoff_pos hs
  have he : cutoff s = ((10:ℝ)^5/s)^2 := by unfold cutoff; rw [div_pow,← pow_mul]
  rw [neg_div,Real.rpow_neg h.le,he,← Real.rpow_natCast_mul (by positivity : 0 ≤ (10:ℝ)^5/s)]
  rw [show ((2:ℕ):ℝ)*(7/2) = (7:ℕ) by norm_num, Real.rpow_natCast]
  rw [div_pow,← pow_mul,inv_div]

private theorem cutoff_diff {F G : ℝ → ℂ} {W a b : ℝ} (hw : 0 < W) (ha : 0 ≤ a)
    (hf : Integrable F) (hg : Integrable G)
    (tf : (∫ t in {t : ℝ | W < |t|}, ‖F t‖) ≤ b)
    (tg : (∫ t in {t : ℝ | W < |t|}, ‖G t‖) ≤ b)
    (he : ∀ t, ‖F t - G t‖ ≤ a * |t|) :
    ‖(∫ t, F t) - ∫ t, G t‖ ≤ 2*a*W^2 + 2*b := by
  let I := Icc (-W) W
  have hc : Iᶜ = {t : ℝ | W < |t|} := by
    ext t
    simp only [I,mem_compl_iff,mem_Icc,mem_setOf_eq,← abs_le,not_le]
  have near : ‖(∫ t in I, F t) - ∫ t in I, G t‖ ≤ 2*a*W^2 := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    refine (norm_setIntegral_le_of_norm_le_const (s:=I) (C:=a*W)
      isCompact_Icc.measure_lt_top (fun t ht =>
        (he t).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) ha))).trans_eq ?_
    rw [show volume.real I = 2*W by
      unfold I
      rw [Real.volume_real_Icc_of_le (by linarith)]
      ring]
    ring
  have far : ‖(∫ t in Iᶜ, F t) - ∫ t in Iᶜ, G t‖ ≤ 2*b := by
    rw [hc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_integral_le_integral_norm F).trans tf)
      ((norm_integral_le_integral_norm G).trans tg))
  rw [← integral_add_compl (s:=I) measurableSet_Icc hf,
    ← integral_add_compl (s:=I) measurableSet_Icc hg,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add near far)

structure Local (i : ℕ) (x : Space) (f : Space → ℝ) : Prop where
  meas : Measurable f
  range : ∀ z, f z ∈ Icc (0:ℝ) 1
  near : ∀ z ∉ closedBall x (1.01*s i), f z = 0
  zero : ∀ z ∉ shell, f z = 0

def complexify (f : Space → ℝ) (z : Space) := (f z : ℂ)

def transform (f g : Space → ℝ) := localIntegral (complexify f) (complexify g)

variable {i : ℕ} {x y : Space} {f g f' g' : Space → ℝ}

theorem Local.bound (hf : Local i x f) (z : Space) : ‖complexify f z‖ ≤ 1 := by
  rw [complexify,Complex.norm_real,Real.norm_of_nonneg (hf.range z).1]
  exact (hf.range z).2

theorem Local.weight (hf : Local i x f) : BallWeight x (s i) (complexify f) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp hf.meas, ⟨1,hf.bound⟩,?_⟩
  intro z hz
  rw [complexify,hf.near _ (by convert hz using 1; unfold radius; norm_num)]
  simp

theorem Local.sq_bound (hf : Local i x f) :
    lpNorm (complexify f) 2 volume ^ 2 ≤ 5*(s i:ℝ)^9 := by
  have B := hf.weight
  have h := (limited (μ:=volume) (D:=closedBall x (1.01*s i)) (b:=1)
    measurableSet_closedBall measure_closedBall_lt_top.ne
    (B.measurable.norm.pow_const 2).aestronglyMeasurable
    (fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (hf.bound _))
    (fun z hz => by simp [complexify,hf.near _ hz])).2
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),one_mul] at h
  rw [norm_sq B.measurable.aestronglyMeasurable]
  exact h.trans ((local_volume i x).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos (s_pos i) _).le))

theorem Local.pair (hf : Local i x f) (hg : Local i y g) :
    Integrable (transform f g) ∧
    (pairMass incidence f g:ℂ) = ∫ t, transform f g t := by
  have hh := incidence_fourier hf.weight.measurable hg.weight.measurable
    hf.weight.bounded hg.weight.bounded
    (fun z hz => by simp [complexify,hf.zero z hz])
    (fun z hz => by simp [complexify,hg.zero z hz])
  refine ⟨hh.1,Eq.trans ?_ hh.2⟩
  rw [pairMass,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,complexify]

private theorem far (p : Position (s i) x y) (hf : Local i x f) (hg : Local i y g) :
    (∫ t in {t : ℝ | cutoff (s i) < |t|}, ‖transform f g t‖) ≤ 50*(s i:ℝ)^17/10^35 := by
  have hs := s_pos i
  have h := (local_tail hf.weight hg.weight hs p.xlo p.ylo p.perp (cutoff_pos hs)).2
  rw [cutoff_pow hs,mul_assoc] at h
  have he : lpNorm (complexify f) 2 volume * lpNorm (complexify g) 2 volume ≤ 5*(s i:ℝ)^9 := by
    nlinarith only [hf.sq_bound,hg.sq_bound,sq_nonneg
      (lpNorm (complexify f) 2 volume - lpNorm (complexify g) 2 volume)]
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ 10*(s i:ℝ)*(s i ^ 7 / 10^35) by positivity)).trans_eq ?_
  ring

theorem local_comparison (p : Position (s i) x y)
    (hf : Local i x f) (hg : Local i y g) (hf' : Local i x f') (hg' : Local i y g')
    {a : ℝ} (ha : 0 ≤ a) (he : ∀ t, ‖transform f g t - transform f' g' t‖ ≤ a * |t|) :
    pairMass incidence f g - pairMass incidence f' g' ≤
      2*a*(cutoff (s i))^2 + 100*(s i:ℝ)^17/10^35 := by
  obtain ⟨hi,eq⟩ := hf.pair hg
  obtain ⟨hi',eq'⟩ := hf'.pair hg'
  have h := cutoff_diff (cutoff_pos (s_pos i)) ha hi hi' (far p hf hg) (far p hf' hg') he
  rw [← eq,← eq',← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans_eq (by ring)

end FiniteBorsuk.Height.Centered
