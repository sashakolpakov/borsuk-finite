module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# The scalar profile for quaternionic projective four-space

The squared first coordinate has beta parameters 2 and 8. We evaluate
its upper tail and the corresponding first moment, then invert the
tail on the closed unit interval. Extending the inverse by its endpoint
values gives a continuous function on the real line. All derivative
formulas concern the interior.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Profile

open Set Filter Topology MeasureTheory

def f (s : ℝ) := 72*s*(1-s)^7
def B (s : ℝ) := (1-s)^8 * (1+8*s)
def gamma (s : ℝ) := 144*s^2*(1-s)^8

variable {s a : ℝ}

theorem continuous_f : Continuous f := by unfold f; fun_prop
theorem continuous_B : Continuous B := by unfold B; fun_prop
theorem continuous_gamma : Continuous gamma := by unfold gamma; fun_prop

theorem f_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < f s := by
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  unfold f
  positivity

theorem gamma_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < gamma s := by
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  unfold gamma
  positivity

@[simp] theorem B_zero : B 0 = 1 := by norm_num [B]
@[simp] theorem B_one : B 1 = 0 := by norm_num [B]
@[simp] theorem gamma_one : gamma 1 = 0 := by norm_num [gamma]
theorem B_half : B (1/2) = 5/256 := by norm_num [B]
theorem gamma_eq (s : ℝ) : gamma s = 2*s*(1-s)*f s := by unfold gamma f; ring

theorem hasDerivAt_B (s : ℝ) : HasDerivAt B (-f s) s := by
  have h := hasDerivAt_id' s
  convert! ((h.const_sub 1).pow 8).mul ((h.const_mul 8).const_add 1) using 1
  unfold f
  norm_num
  ring

theorem hasDerivAt_gamma (s : ℝ) : HasDerivAt gamma (-(4*(5*s-1)*f s)) s := by
  have h := hasDerivAt_id' s
  convert! ((h.pow 2).const_mul 144).mul ((h.const_sub 1).pow 8) using 1
  unfold f
  norm_num
  ring

theorem integral_f (s : ℝ) : (∫ r in s..1, f r) = B s := by
  have hd (x : ℝ) : HasDerivAt (fun r => -B r) (f x) x := by
    simpa using! (hasDerivAt_B x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (continuous_f.intervalIntegrable _ _)]
  simp

theorem integral_gamma (s : ℝ) : (∫ r in s..1, 4*(5*r-1)*f r) = gamma s := by
  have hd (x : ℝ) : HasDerivAt (fun r => -gamma r) (4*(5*x-1)*f x) x := by
    simpa using! (hasDerivAt_gamma x).neg
  have hc : Continuous (fun x => 4*(5*x-1)*f x) := by unfold f; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  simp

/-- Integrate the excess above the threshold, then restore the constant
part of the gradient. The identity holds for all real thresholds. -/
theorem excess_integral (s : ℝ) :
    (∫ r in s..1, (r-s)*(72*r*(1-r)^7)) = (1/5-s) * B s + gamma s / 20 := by
  let P (x : ℝ) := (s-1/5)*B x - gamma x / 20
  have hd (x : ℝ) : HasDerivAt P ((x-s)*(72*x*(1-x)^7)) x := by
    convert! ((hasDerivAt_B x).const_mul (s-1/5)).sub
      ((hasDerivAt_gamma x).div_const 20) using 1
    unfold f
    ring
  have hc : Continuous (fun x : ℝ => (x-s)*(72*x*(1-x)^7)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  unfold P
  rw [gamma_one, B_one]
  ring

theorem gamma_integral {s : ℝ} (_hs : s ∈ Set.Icc (0:ℝ) 1) :
    20 * ((∫ r in s..1, (r-s)*(72*r*(1-r)^7)) + s * B s) - 4 * B s = gamma s := by
  rw [excess_integral]
  ring

theorem strictAntiOn_B : StrictAntiOn B (Icc (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_B.continuousOn
  rw [interior_Icc]
  intro s hs
  rw [(hasDerivAt_B s).deriv]
  exact neg_neg_of_pos (f_pos hs)

theorem B_mem (hs : s ∈ Icc (0:ℝ) 1) : B s ∈ Icc (0:ℝ) 1 := by
  have hm := strictAntiOn_B.antitoneOn
  exact ⟨B_one ▸ hm hs (right_mem_Icc.mpr zero_le_one) hs.2,
    B_zero ▸ hm (left_mem_Icc.mpr zero_le_one) hs hs.1⟩

def tailHomeo : Icc (0:ℝ) 1 ≃ₜ Icc (0:ℝ) 1 := by
  let g : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun x => ⟨B x, B_mem x.prop⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y he => Subtype.ext (strictAntiOn_B.injOn x.prop y.prop
      (congrArg Subtype.val he)), fun y => ?_⟩
    have hy : y.val ∈ Icc (B 1) (B 0) := by simp
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc' zero_le_one continuous_B.continuousOn hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  exact (continuous_B.comp continuous_subtype_val).subtype_mk _

def invB (a : ℝ) : ℝ := (tailHomeo.symm (projIcc 0 1 zero_le_one a)).val

theorem continuous_invB : Continuous invB :=
  continuous_subtype_val.comp (tailHomeo.symm.continuous.comp continuous_projIcc)

theorem invB_mem (a : ℝ) : invB a ∈ Icc (0:ℝ) 1 :=
  (tailHomeo.symm (projIcc 0 1 zero_le_one a)).prop

theorem B_invB (ha : a ∈ Icc (0:ℝ) 1) : B (invB a) = a := by
  unfold invB
  rw [projIcc_of_mem _ ha]
  exact congrArg Subtype.val (tailHomeo.apply_symm_apply ⟨a,ha⟩)

theorem invB_B (hs : s ∈ Icc (0:ℝ) 1) : invB (B s) = s :=
  strictAntiOn_B.injOn (invB_mem _) hs (B_invB (B_mem hs))

@[simp] theorem invB_zero : invB 0 = 1 := by
  simpa using invB_B (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
@[simp] theorem invB_one : invB 1 = 0 := by
  simpa using invB_B (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))

theorem strictAntiOn_invB : StrictAntiOn invB (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  exact (strictAntiOn_B.lt_iff_gt (invB_mem a) (invB_mem b)).mp
    (by rwa [B_invB ha, B_invB hb])

theorem invB_interior (ha : a ∈ Ioo (0:ℝ) 1) : invB a ∈ Ioo (0:ℝ) 1 := by
  have ha' := Ioo_subset_Icc_self ha
  exact ⟨by simpa using strictAntiOn_invB ha' (right_mem_Icc.mpr zero_le_one) ha.2,
    by simpa using strictAntiOn_invB (left_mem_Icc.mpr zero_le_one) ha' ha.1⟩

theorem hasDerivAt_invB (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt invB (-f (invB a))⁻¹ a := by
  refine HasDerivAt.of_local_left_inverse continuous_invB.continuousAt (hasDerivAt_B _)
    (neg_ne_zero.mpr (f_pos (invB_interior ha)).ne') ?_
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with y hy using B_invB hy

def h (a : ℝ) : ℝ := 1 - B (1-invB a)

theorem continuous_h : Continuous h :=
  continuous_const.sub (continuous_B.comp (continuous_const.sub continuous_invB))

theorem h_B (hs : s ∈ Icc (0:ℝ) 1) : h (B s) = 1-B (1-s) := by
  rw [h, invB_B hs]

@[simp] theorem h_zero : h 0 = 0 := by simp [h]
@[simp] theorem h_one : h 1 = 1 := by simp [h]

theorem h_mem (a : ℝ) : h a ∈ Icc (0:ℝ) 1 := by
  have hm := invB_mem a
  have hb := B_mem (s := 1 - invB a) ⟨sub_nonneg.mpr hm.2,sub_le_self _ hm.1⟩
  exact ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩

theorem strictMonoOn_h : StrictMonoOn h (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have hs (x : ℝ) : 1-invB x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (invB_mem x).2, sub_le_self _ (invB_mem x).1⟩
  exact sub_lt_sub_left (strictAntiOn_B (hs a) (hs b)
    (sub_lt_sub_left (strictAntiOn_invB ha hb hab) _)) _

theorem h_half : h (5/256) = 1-5/256 := by
  rw [← B_half, h_B (by norm_num), show (1:ℝ)-1/2 = 1/2 by norm_num]

theorem hasDerivAt_h (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt h ((invB a / (1-invB a))^6) a := by
  have hs := invB_interior ha
  have hs₀ := hs.1.ne'
  have hs₁ := (sub_pos.mpr hs.2).ne'
  convert! ((hasDerivAt_B _).comp a ((hasDerivAt_invB ha).const_sub 1)).const_sub 1 using 1
  simp only [f, sub_sub_cancel]
  field_simp

theorem deriv_h (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv h a = (invB a / (1-invB a))^6 := (hasDerivAt_h ha).deriv

theorem deriv_h_pos (ha : a ∈ Ioo (0:ℝ) 1) : 0 < deriv h a := by
  have hs := invB_interior ha
  rw [deriv_h ha]
  exact pow_pos (div_pos hs.1 (sub_pos.mpr hs.2)) _

theorem hasDerivAt_deriv_h (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv h) ((-12 / gamma (invB a)) * deriv h a) a := by
  have hs := invB_interior ha
  have hs₀ := hs.1.ne'
  have hs₁ := (sub_pos.mpr hs.2).ne'
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun x => (invB x / (1-invB x))^6) ?_ ?_
  · have hi := hasDerivAt_invB ha
    convert! (hi.fun_div (hi.const_sub 1) hs₁).pow 6 using 1
    rw [deriv_h ha]
    norm_num [gamma, f]
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using deriv_h hx

theorem ratio_h (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv h) a / deriv h a = -12 / gamma (invB a) := by
  rw [(hasDerivAt_deriv_h ha).deriv, mul_div_cancel_right₀ _ (deriv_h_pos ha).ne']

/-- A quadratic perturbation in the value of h fixes its endpoints and
strictly increases the logarithmic derivative of its slope. -/
def H (ε a : ℝ) := (h a + ε * (h a)^2) / (1+ε)

variable {ε : ℝ}

theorem continuous_H (ε : ℝ) : Continuous (H ε) :=
  (continuous_h.add (continuous_const.mul (continuous_h.pow 2))).div_const _

@[simp] theorem H_zero (ε : ℝ) : H ε 0 = 0 := by simp [H]

theorem H_one (he : 0 < ε) : H ε 1 = 1 := by
  simp only [H, h_one, one_pow, mul_one]
  exact div_self (by positivity)

theorem H_mem (he : 0 < ε) (a : ℝ) : H ε a ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hh,hu⟩ := h_mem a
  unfold H
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact add_le_add hu (mul_le_of_le_one_right he.le (pow_le_one₀ hh hu))

theorem strictMonoOn_H (he : 0 < ε) : StrictMonoOn (H ε) (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have ht := strictMonoOn_h ha hb hab
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le ht
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h_mem _).1 ht.le 2) he.le)) (by positivity)

theorem hasDerivAt_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (H ε) ((1+2*ε*h a) * deriv h a / (1+ε)) a := by
  have h₁ := (hasDerivAt_h ha).differentiableAt.hasDerivAt
  convert! (h₁.add ((h₁.pow 2).const_mul ε)).div_const (1+ε) using 1
  ring

theorem deriv_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (H ε) a = (1+2*ε*h a) * deriv h a / (1+ε) := (hasDerivAt_H ε ha).deriv

theorem deriv_H_pos (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) : 0 < deriv (H ε) a := by
  have hh := (h_mem a).1
  have hd := deriv_h_pos ha
  rw [deriv_H ε ha]
  positivity

theorem hasDerivAt_deriv_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (H ε))
      ((2*ε*(deriv h a)^2 + (1+2*ε*h a) * deriv (deriv h) a) / (1+ε)) a := by
  have h₁ := (hasDerivAt_h ha).differentiableAt.hasDerivAt
  have h₂ := (hasDerivAt_deriv_h ha).differentiableAt.hasDerivAt
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun x => (1+2*ε*h x)*deriv h x / (1+ε)) ?_ ?_
  · convert! ((((h₁.const_mul (2*ε)).const_add 1).mul h₂).div_const (1+ε)) using 1
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using deriv_H ε hx

theorem ratio_H (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (H ε)) a / deriv (H ε) a =
      -12 / gamma (invB a) + 2*ε*deriv h a / (1+2*ε*h a) := by
  have hh := (h_mem a).1
  have hd := deriv_h_pos ha
  have h₁ : 0 < 1+2*ε*h a := by positivity
  rw [← ratio_h ha, (hasDerivAt_deriv_H ε ha).deriv, deriv_H ε ha]
  field_simp
  ring

theorem ratio_H_gt (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    -12 / gamma (invB a) < deriv (deriv (H ε)) a / deriv (H ε) a := by
  rw [ratio_H he ha]
  have hh := (h_mem a).1
  have hd := deriv_h_pos ha
  exact lt_add_of_pos_right _ (by positivity)

theorem ratio_h_lt_ratio_H (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv h) a / deriv h a < deriv (deriv (H ε)) a / deriv (H ε) a := by
  rw [ratio_h ha]
  exact ratio_H_gt he ha

theorem h_violation {α : ℝ} (ha : 5/256 < α) (ha' : α ≤ 1) :
    1 < h α + α := by
  have hα := strictMonoOn_h (show (5/256 : ℝ) ∈ Icc 0 1 by norm_num)
    ⟨le_trans (by norm_num) ha.le, ha'⟩ ha
  rw [h_half] at hα
  linarith

/-- The gap itself gives an explicit perturbation retaining any violation. -/
theorem exists_tilt_pair {a b : ℝ} (hb : 0 ≤ b) (hgap : 1 < h a + b) :
    ∃ ε > 0, 1 < H ε a + b := by
  let ε := (h a + b - 1)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hgap)
  refine ⟨ε, he, ?_⟩
  rw [H, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  have hx : ε < h a + b - 1 := half_lt_self (sub_pos.mpr hgap)
  nlinarith [mul_nonneg he.le hb, mul_nonneg he.le (sq_nonneg (h a))]

theorem exists_tilt {α : ℝ} (ha : 5/256 < α) (ha' : α ≤ 1) :
    ∃ ε > 0, 1 < H ε α + α :=
  exists_tilt_pair (le_trans (by norm_num) ha.le) (h_violation ha ha')

end FiniteBorsuk.Hurwitz.Profile
