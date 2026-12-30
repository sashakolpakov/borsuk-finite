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
# The two beta profiles for even real block dimension

Write u = m/2−1 and v = m(n−1)/2−1. The parameters below cover
u=0 and u=1 simultaneously. The quadratic perturbation of the profile
fixes both endpoints and strictly increases its logarithmic derivative.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.RankCap

open Set Filter Topology MeasureTheory

structure Beta where
  u : ℕ
  v : ℕ
  small : u ≤ 1
  gap : u < v

namespace Beta
variable (p : Beta)

def m : ℝ := 2*((p.u:ℝ)+1)
def N : ℝ := 2*((p.u:ℝ)+p.v+2)
def c : ℝ := ((p.v:ℝ)+1)*(1+p.u*((p.v:ℝ)+1))
def k : ℕ := p.v - p.u

theorem m_pos : 0 < p.m := by unfold m; positivity
theorem N_pos : 0 < p.N := by unfold N; positivity
theorem c_pos : 0 < p.c := by unfold c; positivity
theorem k_pos : 0 < p.k := Nat.sub_pos_of_lt p.gap
theorem k_eq : (p.k:ℝ) = p.N/2-p.m := by
  rw [k,Nat.cast_sub p.gap.le,N,m]
  ring

def f (s : ℝ) := p.c * s^p.u * (1-s)^p.v
def B (s : ℝ) := (1-s)^(p.v+1)*(1+p.u*((p.v:ℝ)+1)*s)
def gamma (s : ℝ) := 2*p.c * s^(p.u+1) * (1-s)^(p.v+1)

variable {s a : ℝ}

theorem continuous_f : Continuous p.f := by unfold f; fun_prop
theorem continuous_B : Continuous p.B := by unfold B; fun_prop
theorem continuous_gamma : Continuous p.gamma := by unfold gamma; fun_prop

theorem f_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < p.f s :=
  mul_pos (mul_pos p.c_pos (pow_pos hs.1 _)) (pow_pos (sub_pos.mpr hs.2) _)

theorem gamma_eq (s : ℝ) : p.gamma s = 2*s*(1-s)*p.f s := by
  unfold gamma f
  rw [pow_succ,pow_succ _ p.v]
  ring

theorem gamma_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < p.gamma s := by
  rw [p.gamma_eq]
  exact mul_pos (mul_pos (mul_pos two_pos hs.1) (sub_pos.mpr hs.2)) (p.f_pos hs)

@[simp] theorem B_zero : p.B 0 = 1 := by simp [B]
@[simp] theorem B_one : p.B 1 = 0 := by simp [B]
@[simp] theorem gamma_one : p.gamma 1 = 0 := by simp [gamma]
@[simp] theorem gamma_zero : p.gamma 0 = 0 := by simp [gamma]

theorem hasDerivAt_B (s : ℝ) : HasDerivAt p.B (-p.f s) s := by
  have h := hasDerivAt_id' s
  convert! ((h.const_sub 1).pow (p.v+1)).mul
    ((h.const_mul ((p.u:ℝ)*(p.v+1))).const_add 1) using 1
  unfold f c
  have hu := p.small
  rcases (show p.u=0 ∨ p.u=1 by omega) with h|h <;>
    simp only [h,Nat.cast_add,Nat.cast_one,Nat.cast_zero,pow_zero,pow_one,Nat.add_sub_cancel,
      pow_succ _ p.v,Pi.pow_apply] <;> ring

theorem hasDerivAt_gamma (s : ℝ) :
    HasDerivAt p.gamma (-((p.N*s-p.m)*p.f s)) s := by
  have h := hasDerivAt_id' s
  convert! ((h.pow (p.u+1)).const_mul (2*p.c)).mul ((h.const_sub 1).pow (p.v+1)) using 1
  simp only [f,m,N,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ _ p.u,pow_succ _ p.v,Pi.pow_apply]
  ring

theorem integral_f (s : ℝ) : (∫ r in s..1, p.f r) = p.B s := by
  have hd (x : ℝ) : HasDerivAt (fun r => -p.B r) (p.f x) x := by
    simpa using! (p.hasDerivAt_B x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (p.continuous_f.intervalIntegrable _ _)]
  simp

theorem integral_gamma (s : ℝ) :
    (∫ r in s..1, (p.N*r-p.m)*p.f r) = p.gamma s := by
  have hd (x : ℝ) : HasDerivAt (fun r => -p.gamma r) ((p.N*x-p.m)*p.f x) x := by
    simpa using! (p.hasDerivAt_gamma x).neg
  have hc : Continuous (fun x => (p.N*x-p.m)*p.f x) := by unfold f; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  simp

theorem strictAntiOn_B : StrictAntiOn p.B (Icc (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuous_B.continuousOn
  rw [interior_Icc]
  intro s hs
  rw [(p.hasDerivAt_B s).deriv]
  exact neg_neg_of_pos (p.f_pos hs)

theorem B_mem (hs : s ∈ Icc (0:ℝ) 1) : p.B s ∈ Icc (0:ℝ) 1 := by
  have hm := p.strictAntiOn_B.antitoneOn
  exact ⟨p.B_one ▸ hm hs (right_mem_Icc.mpr zero_le_one) hs.2,
    p.B_zero ▸ hm (left_mem_Icc.mpr zero_le_one) hs hs.1⟩

def tailHomeo : Icc (0:ℝ) 1 ≃ₜ Icc (0:ℝ) 1 := by
  let g : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun x => ⟨p.B x, p.B_mem x.prop⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y he => Subtype.ext (p.strictAntiOn_B.injOn x.prop y.prop
      (congrArg Subtype.val he)), fun y => ?_⟩
    have hy : y.val ∈ Icc (p.B 1) (p.B 0) := by simp
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc' zero_le_one p.continuous_B.continuousOn hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  exact (p.continuous_B.comp continuous_subtype_val).subtype_mk _

def invB (a : ℝ) : ℝ := (p.tailHomeo.symm (projIcc 0 1 zero_le_one a)).val

theorem continuous_invB : Continuous p.invB :=
  continuous_subtype_val.comp (p.tailHomeo.symm.continuous.comp continuous_projIcc)

theorem invB_mem (a : ℝ) : p.invB a ∈ Icc (0:ℝ) 1 :=
  (p.tailHomeo.symm (projIcc 0 1 zero_le_one a)).prop

theorem B_invB (ha : a ∈ Icc (0:ℝ) 1) : p.B (p.invB a) = a := by
  unfold invB
  rw [projIcc_of_mem _ ha]
  exact congrArg Subtype.val (p.tailHomeo.apply_symm_apply ⟨a,ha⟩)

theorem invB_B (hs : s ∈ Icc (0:ℝ) 1) : p.invB (p.B s) = s :=
  p.strictAntiOn_B.injOn (p.invB_mem _) hs (p.B_invB (p.B_mem hs))

@[simp] theorem invB_zero : p.invB 0 = 1 := by
  simpa using p.invB_B (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
@[simp] theorem invB_one : p.invB 1 = 0 := by
  simpa using p.invB_B (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))

theorem strictAntiOn_invB : StrictAntiOn p.invB (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  exact (p.strictAntiOn_B.lt_iff_gt (p.invB_mem a) (p.invB_mem b)).mp
    (by rwa [p.B_invB ha, p.B_invB hb])

theorem invB_interior (ha : a ∈ Ioo (0:ℝ) 1) : p.invB a ∈ Ioo (0:ℝ) 1 := by
  have ha' := Ioo_subset_Icc_self ha
  exact ⟨by simpa using p.strictAntiOn_invB ha' (right_mem_Icc.mpr zero_le_one) ha.2,
    by simpa using p.strictAntiOn_invB (left_mem_Icc.mpr zero_le_one) ha' ha.1⟩

theorem hasDerivAt_invB (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt p.invB (-p.f (p.invB a))⁻¹ a := by
  refine HasDerivAt.of_local_left_inverse p.continuous_invB.continuousAt (p.hasDerivAt_B _)
    (neg_ne_zero.mpr (p.f_pos (p.invB_interior ha)).ne') ?_
  filter_upwards [Icc_mem_nhds ha.1 ha.2] with y hy using p.B_invB hy

def h (a : ℝ) : ℝ := 1 - p.B (1-p.invB a)

theorem continuous_h : Continuous p.h :=
  continuous_const.sub (p.continuous_B.comp (continuous_const.sub p.continuous_invB))

theorem h_B (hs : s ∈ Icc (0:ℝ) 1) : p.h (p.B s) = 1-p.B (1-s) := by
  rw [h, p.invB_B hs]

@[simp] theorem h_zero : p.h 0 = 0 := by simp [h]
@[simp] theorem h_one : p.h 1 = 1 := by simp [h]

theorem h_mem (a : ℝ) : p.h a ∈ Icc (0:ℝ) 1 := by
  have hm := p.invB_mem a
  have hb := p.B_mem (s := 1 - p.invB a) ⟨sub_nonneg.mpr hm.2,sub_le_self _ hm.1⟩
  exact ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩

theorem strictMonoOn_h : StrictMonoOn p.h (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have hs (x : ℝ) : 1-p.invB x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (p.invB_mem x).2, sub_le_self _ (p.invB_mem x).1⟩
  exact sub_lt_sub_left (p.strictAntiOn_B (hs a) (hs b)
    (sub_lt_sub_left (p.strictAntiOn_invB ha hb hab) _)) _

theorem h_half : p.h (p.B (1/2)) = 1-p.B (1/2) := by
  rw [p.h_B (by norm_num), show (1:ℝ)-1/2 = 1/2 by norm_num]

theorem hasDerivAt_h (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt p.h ((p.invB a / (1-p.invB a))^p.k) a := by
  have hs := p.invB_interior ha
  have hs₀ := hs.1.ne'
  have hs₁ := (sub_pos.mpr hs.2).ne'
  have hc := p.c_pos.ne'
  convert! ((p.hasDerivAt_B _).comp a ((p.hasDerivAt_invB ha).const_sub 1)).const_sub 1 using 1
  have he : p.v = p.u+p.k := (Nat.add_sub_of_le p.gap.le).symm
  rw [div_pow]
  simp only [f,sub_sub_cancel,he,pow_add]
  field_simp

theorem deriv_h (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv p.h a = (p.invB a / (1-p.invB a))^p.k := (p.hasDerivAt_h ha).deriv

theorem deriv_h_pos (ha : a ∈ Ioo (0:ℝ) 1) : 0 < deriv p.h a := by
  have hs := p.invB_interior ha
  rw [p.deriv_h ha]
  exact pow_pos (div_pos hs.1 (sub_pos.mpr hs.2)) _

theorem hasDerivAt_deriv_h (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv p.h) ((-(2*(p.k:ℝ)) / p.gamma (p.invB a)) * deriv p.h a) a := by
  have hs := p.invB_interior ha
  have hs₀ := hs.1.ne'
  have hs₁ := (sub_pos.mpr hs.2).ne'
  have hf := (p.f_pos hs).ne'
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun x => (p.invB x / (1-p.invB x))^p.k) ?_ ?_
  · have hi := p.hasDerivAt_invB ha
    convert! (hi.fun_div (hi.const_sub 1) hs₁).pow p.k using 1
    rw [p.deriv_h ha,p.gamma_eq,
      show (p.invB a/(1-p.invB a))^p.k =
        (p.invB a/(1-p.invB a))^(p.k-1) * (p.invB a/(1-p.invB a)) by
        rw [←pow_succ,Nat.sub_add_cancel p.k_pos]]
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using p.deriv_h hx

theorem ratio_h (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv p.h) a / deriv p.h a = -(2*(p.k:ℝ)) / p.gamma (p.invB a) := by
  rw [(p.hasDerivAt_deriv_h ha).deriv, mul_div_cancel_right₀ _ (p.deriv_h_pos ha).ne']

/-- A quadratic perturbation in the value of p.h fixes its endpoints and
strictly increases the logarithmic derivative of its slope. -/
def H (ε a : ℝ) := (p.h a + ε * (p.h a)^2) / (1+ε)

variable {ε : ℝ}

theorem continuous_H (ε : ℝ) : Continuous (p.H ε) :=
  (p.continuous_h.add (continuous_const.mul (p.continuous_h.pow 2))).div_const _

@[simp] theorem H_zero (ε : ℝ) : p.H ε 0 = 0 := by simp [H]

theorem H_one (he : 0 < ε) : p.H ε 1 = 1 := by
  simp only [H, p.h_one, one_pow, mul_one]
  exact div_self (by positivity)

theorem H_mem (he : 0 < ε) (a : ℝ) : p.H ε a ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hh,hu⟩ := p.h_mem a
  unfold H
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact add_le_add hu (mul_le_of_le_one_right he.le (pow_le_one₀ hh hu))

theorem strictMonoOn_H (he : 0 < ε) : StrictMonoOn (p.H ε) (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have ht := p.strictMonoOn_h ha hb hab
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le ht
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.h_mem _).1 ht.le 2) he.le)) (by positivity)

theorem hasDerivAt_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (p.H ε) ((1+2*ε*p.h a) * deriv p.h a / (1+ε)) a := by
  have h₁ := (p.hasDerivAt_h ha).differentiableAt.hasDerivAt
  convert! (h₁.add ((h₁.pow 2).const_mul ε)).div_const (1+ε) using 1
  ring

theorem deriv_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (p.H ε) a = (1+2*ε*p.h a) * deriv p.h a / (1+ε) := (p.hasDerivAt_H ε ha).deriv

theorem deriv_H_pos (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) : 0 < deriv (p.H ε) a := by
  have hh := (p.h_mem a).1
  have hd := p.deriv_h_pos ha
  rw [p.deriv_H ε ha]
  positivity

theorem hasDerivAt_deriv_H (ε : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (p.H ε))
      ((2*ε*(deriv p.h a)^2 + (1+2*ε*p.h a) * deriv (deriv p.h) a) / (1+ε)) a := by
  have h₁ := (p.hasDerivAt_h ha).differentiableAt.hasDerivAt
  have h₂ := (p.hasDerivAt_deriv_h ha).differentiableAt.hasDerivAt
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun x => (1+2*ε*p.h x)*deriv p.h x / (1+ε)) ?_ ?_
  · convert! ((((h₁.const_mul (2*ε)).const_add 1).mul h₂).div_const (1+ε)) using 1
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using p.deriv_H ε hx

theorem ratio_H (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (p.H ε)) a / deriv (p.H ε) a =
      -(2*(p.k:ℝ)) / p.gamma (p.invB a) + 2*ε*deriv p.h a / (1+2*ε*p.h a) := by
  have hh := (p.h_mem a).1
  have hd := p.deriv_h_pos ha
  have h₁ : 0 < 1+2*ε*p.h a := by positivity
  rw [← p.ratio_h ha, (p.hasDerivAt_deriv_H ε ha).deriv, p.deriv_H ε ha]
  field_simp
  ring

theorem ratio_H_gt (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    -(2*(p.k:ℝ)) / p.gamma (p.invB a) < deriv (deriv (p.H ε)) a / deriv (p.H ε) a := by
  rw [p.ratio_H he ha]
  have hh := (p.h_mem a).1
  have hd := p.deriv_h_pos ha
  exact lt_add_of_pos_right _ (by positivity)

theorem ratio_h_lt_ratio_H (he : 0 < ε) (ha : a ∈ Ioo (0:ℝ) 1) :
    deriv (deriv p.h) a / deriv p.h a < deriv (deriv (p.H ε)) a / deriv (p.H ε) a := by
  rw [p.ratio_h ha]
  exact p.ratio_H_gt he ha

/-- The gap itself gives an explicit perturbation retaining any violation. -/
theorem exists_tilt_pair {a b : ℝ} (hb : 0 ≤ b) (hgap : 1 < p.h a + b) :
    ∃ ε > 0, 1 < p.H ε a + b := by
  let ε := (p.h a + b - 1)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hgap)
  refine ⟨ε, he, ?_⟩
  rw [H, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  have hx : ε < p.h a + b - 1 := half_lt_self (sub_pos.mpr hgap)
  nlinarith [mul_nonneg he.le hb, mul_nonneg he.le (sq_nonneg (p.h a))]

end Beta
end FiniteBorsuk.RankCap
