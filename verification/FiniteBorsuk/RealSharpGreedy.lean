import FiniteBorsuk.RealSharpAveraging
import FiniteBorsuk.RealSharpCapGrowth
import LeanShadow.SphericalCaps

/-!
# Covering the whole sphere by open caps

We average the area still uncovered at each step. A single point missed
after enlargement would give a whole cap of fixed angular radius missed
before enlargement, so no finite net is required.
-/

noncomputable section
open MeasureTheory Filter Topology Set Real ShadowVerification
open Spherical SphericalCaps CapFunctions
open scoped Classical

namespace FiniteBorsuk.RealSharp

private theorem at_most_average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ) :
    ∃ x, f x ≤ ∫ y, f y ∂μ := by
  by_contra! h
  let c := ∫ y, f y ∂μ
  have he : (∫ x, (f x - c) ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sub_nonneg.mpr (h x).le)
    (hf.sub (integrable_const c))).mp he).exists
  exact (sub_pos.mpr (h x)).ne' hx

variable {n : ℕ}

theorem greedy_cap [NeZero n] (hn : 1 < n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (π/2))
    (U : Set (S n)) (hU : MeasurableSet U) :
    ∃ a : S n, area volume (U \ cap a r) ≤ area volume U * (1 - capMass (n-2) r) := by
  let μ : Measure (S n) := probability volume
  let W : Set (S n × S n) := {p | p.2 ∈ U ∧ p.2 ∉ cap p.1 r}
  have hm : MeasurableSet W :=
    (hU.preimage measurable_snd).inter
      (measurableSet_lt measurable_const (by fun_prop) :
        MeasurableSet {p : S n × S n |
          cos r < |inner ℝ (p.1 : E n) (p.2 : E n)|}).compl
  let f (a x : S n) : ℝ := W.indicator 1 (a,x)
  have hi : Integrable (Function.uncurry f) (μ.prod μ) :=
    (integrable_const (1:ℝ)).indicator hm
  have first (a : S n) : (∫ x, f a x ∂μ) = area volume (U \ cap a r) := by
    have e : f a = (U \ cap a r).indicator (fun _ => (1:ℝ)) := by
      ext x
      simp [f, W, Set.indicator, Set.mem_sdiff]
    rw [e]
    exact integral_indicator_one (hU.diff (cap_measurable a r))
  have second (x : S n) :
      (∫ a, f a x ∂μ) = U.indicator (fun _ => 1 - capMass (n-2) r) x := by
    by_cases hx : x ∈ U
    · have e : (fun a => f a x) = (cap x r)ᶜ.indicator 1 := by
        ext a
        simp [f, W, Set.indicator, hx, cap, real_inner_comm (x : E n) (a : E n)]
      have hd : 1 < Module.finrank ℝ (E n) := by simpa [E] using hn
      have hc : μ.real (cap x r) = capMass (n-2) r := by
        simpa [E, area, μ] using cap_area volume hd x r hr
      rw [e, integral_indicator_one (cap_measurable x r).compl,
        probReal_compl_eq_one_sub (cap_measurable x r), hc, Set.indicator_of_mem hx]
    · simp [f, W, Set.indicator, hx]
  obtain ⟨a,ha⟩ := at_most_average hi.integral_prod_left
  change (∫ x, f a x ∂μ) ≤ ∫ b, ∫ x, f b x ∂μ ∂μ at ha
  rw [first, integral_integral_swap hi] at ha
  simp_rw [second] at ha
  rw [integral_indicator hU, setIntegral_const, smul_eq_mul] at ha
  exact ⟨a,ha⟩

theorem greedy_caps [NeZero n] (hn : 1 < n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (π/2)) (k : ℕ) :
    ∃ c : Fin k → S n, ∃ U : Set (S n), MeasurableSet U ∧
      area volume U ≤ (1 - capMass (n-2) r)^k ∧ ∀ x, (∀ i, x ∉ cap (c i) r) → x ∈ U := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,univ,MeasurableSet.univ,by simpa using area_le_one volume (univ : Set (S n)),
      fun _ _ => trivial⟩
  | succ k ih =>
    obtain ⟨c,U,hU,hu,h⟩ := ih
    obtain ⟨a,ha⟩ := greedy_cap hn hr U hU
    refine ⟨Fin.cons a c, U \ cap a r, hU.diff (cap_measurable a r), ?_, ?_⟩
    · rw [pow_succ]
      exact ha.trans (mul_le_mul_of_nonneg_right hu
        (sub_nonneg.mpr (cap_le_one _ hr.1 hr.2)))
    · intro x hx
      exact ⟨h x fun i => by simpa using hx i.succ, by simpa using hx 0⟩

private theorem margin {r : ℝ} (hr : 0 < r) (h : r < π/4) :
    ∃ s : ℝ, 0 < s ∧ s ≤ π/2 ∧ 2 - 2 * cos s < (cos r - cos (π/4))^2 := by
  have hp : cos (π/4) < cos r :=
    strictAntiOn_cos ⟨hr.le,by linarith [pi_pos]⟩ ⟨by positivity,by linarith [pi_pos]⟩ h
  have hi : ∀ᶠ s in 𝓝 (0:ℝ), 2 - 2 * cos s < (cos r - cos (π/4))^2 :=
    (show Continuous (fun s => 2 - 2 * cos s) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using sq_pos_of_pos (sub_pos.mpr hp)))
  have g : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  exact (g.and (((gt_mem_nhds (show (0:ℝ) < π/2 by positivity)).mono fun _ h => h.le).and hi
    |>.filter_mono nhdsWithin_le_nhds)).exists

private theorem miss_ball {r s : ℝ} (hp : 0 < cos r - cos (π/4)) (h : 2 - 2 * cos s < (cos r - cos (π/4))^2)
    (a x y : S n) (hx : x ∉ cap a (π/4)) (hy : y ∈ cap x s) : y ∉ cap a r := by
  intro he
  change cos r < |inner ℝ (a : E n) (y : E n)| at he
  change ¬ cos (π/4) < |inner ℝ (a : E n) (x : E n)| at hx
  change cos s < |inner ℝ (x : E n) (y : E n)| at hy
  have hn (b : S n) : ‖(b : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp b.prop
  have hh : cos r - cos (π/4) < |inner ℝ (a : E n) (y : E n)| -
      |inner ℝ (a : E n) (x : E n)| := by linarith [le_of_not_gt hx]
  rw [abs_eq_max_neg, lt_max_iff] at hy
  rcases hy with hxy | hxy
  · have e := abs_sub_abs_le_abs_sub (inner ℝ (a : E n) (y : E n)) (inner ℝ (a : E n) (x : E n))
    rw [← inner_sub_right] at e
    have et := hh.trans_le (e.trans (abs_real_inner_le_norm ..))
    rw [hn a, one_mul] at et
    have eg := pow_lt_pow_left₀ et hp.le (show 2 ≠ 0 by decide)
    rw [norm_sub_sq_real, hn x, hn y, real_inner_comm (x : E n) (y : E n)] at eg
    linarith
  · have e := abs_sub_abs_le_abs_sub (inner ℝ (a : E n) (y : E n)) (-inner ℝ (a : E n) (x : E n))
    rw [abs_neg, sub_neg_eq_add, ← inner_add_right] at e
    have et := hh.trans_le (e.trans (abs_real_inner_le_norm ..))
    rw [hn a, one_mul] at et
    have eg := pow_lt_pow_left₀ et hp.le (show 2 ≠ 0 by decide)
    rw [norm_add_sq_real, hn x, hn y, real_inner_comm (x : E n) (y : E n)] at eg
    linarith

private theorem geometric_budget {s C : ℝ} (hC : 0 < C) (hs : 0 < s) (hu : s ≤ 1)
    (hn : 1 ≤ n) :
    ∃ k : ℕ, (k:ℝ) ≤ (C+1)*n/s ∧ (1-s)^k ≤ exp (-C)^n := by
  let k := ⌈C*n/s⌉₊
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : (k:ℝ) * s ≥ C*n := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  refine ⟨k,?_,?_⟩
  · have hl : (k:ℝ) < C*n/s + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht : 1 ≤ (n:ℝ)/s := (one_le_div hs).mpr (hu.trans hp)
    rw [add_mul,one_mul,add_div]
    exact hl.le.trans (add_le_add_right ht _)
  · have he : 1 - s ≤ exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hu) he k).trans
    rw [← exp_nat_mul, ← exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)

private theorem cap_decay {s : ℝ} (hs : 0 < s) (hu : s ≤ π/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, exp (-C)^n < capMass (n-2) s := by
  let C := 1 - log (sin s)
  have hh := sine_positive hs hu
  have hc : exp (-C) < sin s := by
    conv_rhs => rw [← exp_log hh]
    rw [exp_lt_exp]
    unfold C
    linarith
  refine ⟨C,sub_pos.mpr (lt_of_le_of_lt (log_nonpos hh.le (sin_le_one _)) zero_lt_one),?_⟩
  filter_upwards [(cap_limit hs hu).eventually (lt_mem_nhds hc), eventually_ge_atTop 1] with n h hn
  by_contra! hg
  have e := root_mono n (cap_positive _ hs hu).le hg
  rw [root_pow (by omega) (exp_pos _).le] at e
  exact h.not_ge e

/-- A deterministic full cover with the same exponential rate as the
reciprocal of the cap area at any fixed smaller angle. -/
theorem caps_eventually {r : ℝ} (hr : 0 < r) (h : r < π/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k:ℝ) ≤ C*n/capMass (n-2) r ∧
      ∃ c : Fin k → S n, ∀ x, ∃ i, x ∈ cap (c i) (π/4) := by
  have hu : r ≤ π/2 := by linarith [pi_pos]
  obtain ⟨s,hs,hs',hg⟩ := margin hr h
  obtain ⟨C,hC,he⟩ := cap_decay hs hs'
  have hp : 0 < cos r - cos (π/4) :=
    sub_pos.mpr (strictAntiOn_cos ⟨hr.le,by linarith [pi_pos]⟩
      ⟨by positivity,by linarith [pi_pos]⟩ h)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [he, eventually_ge_atTop 2] with n hn hd
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨k,hk,hm⟩ := geometric_budget hC (cap_positive (n-2) hr hu)
    (cap_le_one _ hr.le hu) (show 1 ≤ n by omega)
  obtain ⟨c,U,_,hU,hmiss⟩ := greedy_caps (show 1 < n by omega) (r := r) ⟨hr.le,hu⟩ k
  refine ⟨k,hk,c,?_⟩
  intro x
  by_contra! hx
  have hsub : cap x s ⊆ U :=
    fun y hy => hmiss y fun i => miss_ball hp hg _ _ _ (hx i) hy
  have e : area volume (cap x s) ≤ area volume U := measureReal_mono hsub
  have hdim : 1 < Module.finrank ℝ (E n) := by simpa [E] using (show 1 < n by omega)
  have harea : area volume (cap x s) = capMass (n-2) s := by
    simpa [E] using cap_area volume hdim x s ⟨hs.le,hs'⟩
  rw [harea] at e
  exact hn.not_ge (e.trans (hU.trans hm))

end FiniteBorsuk.RealSharp
