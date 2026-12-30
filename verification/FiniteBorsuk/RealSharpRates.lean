import FiniteBorsuk.RealSharpProjector
import FiniteBorsuk.RealSharpGreedy
import LeanShadow.DoubleCap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sharp growth of the ordinary orthogonality graph

The lower bound uses the conull measurable coloring equivalent to an
arbitrary coloring. The upper bound uses a whole-sphere cover.
-/

noncomputable section
open MeasureTheory Filter Topology Set Real ShadowVerification
open Spherical SphericalCaps CapFunctions
open scoped Classical

namespace FiniteBorsuk.RealSharp

/-- The fractional statement also allows deleting any of the edges
between representatives. Compactness of the linear program delivers
a true minimum for every such relation. -/
theorem finite_subgraph_bound {n : ℕ} [NeZero n]
    {ι : Type} [Fintype ι] (x : ι → S n) (R : ι → ι → Prop)
    (h : ∀ i j, R i j → sphericalEdge x i j) :
    IsLeast (costs R) (fractional R) ∧ fractional R ≤ (alpha n)⁻¹ := by
  have hs : costs (sphericalEdge x) ⊆ costs R := by
    rintro _ ⟨w,hw,he,hc,ht⟩
    exact ⟨w,hw,fun s hf => he s fun hs => hf fun i hi j hj e =>
      hs i hi j hj (h i j e),hc,ht⟩
  obtain ⟨a,ha,hp⟩ := exists_lt_of_lt_csSup (areas_nonempty n) (alpha_pos n)
  have hne : (costs (sphericalEdge x)).Nonempty := ⟨_,rotation_weights x ha hp⟩
  exact ⟨fractional_minimum (hne.mono hs),
    (fractional_le (hs (fractional_minimum hne).1)).trans (fractional_upper x)⟩

/-- Any family covering the induced rational subgraphs and contained
in all spherical subgraphs has this same fractional supremum. -/
theorem fractional_intermediate (n : ℕ) [NeZero n] (hn : 7 ≤ n) (T : Set ℝ)
    (hlo : rationalFractions n ⊆ T)
    (hhi : ∀ t ∈ T, ∃ (ι : Type) (_ : Fintype ι) (x : ι → S n) (R : ι → ι → Prop),
      (∀ i j, R i j → sphericalEdge x i j) ∧ t = fractional R) :
    sSup T = (alpha n)⁻¹ := by
  obtain ⟨_,s,hs,_⟩ := ratios_nonempty n
  have hne : (rationalFractions n).Nonempty := ⟨_,s,hs,rfl⟩
  have hub : (alpha n)⁻¹ ∈ upperBounds T := by
    intro t ht
    obtain ⟨ι,_,x,R,h,rfl⟩ := hhi t ht
    exact (finite_subgraph_bound x R h).2
  exact le_antisymm (csSup_le (hne.mono hlo) hub)
    ((fractional_transfer n hn).1.symm.trans_le (csSup_le_csSup ⟨_,hub⟩ hne hlo))

/-- Integer representatives and their distinct real projective lines. -/
abbrev Presentation (n : ℕ) := {x : IV n // x ≠ 0}

def spanned {n : ℕ} (x : Presentation n) := Submodule.span ℝ {vector x.val}

abbrev RationalLine (n : ℕ) := ↥(Set.range (spanned (n := n)))

def lineOf {n : ℕ} (x : Presentation n) : RationalLine n := ⟨_,Set.mem_range_self x⟩

def lineColorable (n k : ℕ) : Prop :=
  ∃ c : RationalLine n → Fin k, ∀ x y : Presentation n,
    c (lineOf x) = c (lineOf y) → dot x.val y.val ≠ 0

theorem line_iff_presentation (n k : ℕ) : lineColorable n k ↔ rationalColorable n k := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c ∘ lineOf,hc⟩
  rintro ⟨c,hc⟩
  have h (L : RationalLine n) : ∃ x : Presentation n, spanned x = L.val := L.prop
  choose g hg using h
  have he (x : Presentation n) : ∃ t : ℝ, t • vector x.val = vector (g (lineOf x)).val := by
    apply Submodule.mem_span_singleton.mp
    change vector (g (lineOf x)).val ∈ (lineOf x).val
    rw [← hg]
    exact Submodule.mem_span_singleton_self _
  refine ⟨c ∘ g,?_⟩
  intro x y hxy hz
  apply hc _ _ hxy
  obtain ⟨a,ha⟩ := he x
  obtain ⟨b,hb⟩ := he y
  have hzero : (dot (g (lineOf x)).val (g (lineOf y)).val : ℝ) = 0 := by
    rw [← vector_dot, ← ha, ← hb, inner_smul_left, inner_smul_right, vector_dot, hz,
      Int.cast_zero, mul_zero, mul_zero]
  exact_mod_cast hzero

theorem ordinary_minima (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    IsLeast {k | lineColorable n k} (sphereNumber n) ∧
    IsLeast {k | sphereColorable n k} (sphereNumber n) ∧
    IsLeast {k | conullCover n k} (sphereNumber n) := by
  have h : IsLeast {k | sphereColorable n k} (sphereNumber n) :=
    ⟨sphere_minimum n, fun _ hk => Nat.sInf_le (s := {k | sphereColorable n k}) hk⟩
  have h₁ : {k | lineColorable n k} = {k | sphereColorable n k} := Set.ext fun k =>
    (line_iff_presentation n k).trans (ordinary_transfer n k hn).1
  have h₂ : {k | sphereColorable n k} = {k | conullCover n k} := Set.ext fun k =>
    (ordinary_transfer n k hn).2
  exact ⟨h₁.symm ▸ h,h,h₂ ▸ h⟩

theorem alpha_eq_delta (n : ℕ) [NeZero n] (hn : 2 < n) :
    alpha n = capMass (n-2) (π/4) := by
  have hd : 2 < Module.finrank ℝ (E n) := by simpa [E] using hn
  apply le_antisymm
  · apply csSup_le (areas_nonempty n)
    rintro _ ⟨A,hm,hi,rfl⟩
    simpa only [DoubleCap.delta,Fintype.card_fin] using
      DoubleCap.double_cap_bound volume hd A hm.nullMeasurableSet hi
  · obtain ⟨A,hm,hi,he⟩ := DoubleCap.double_cap_attainment volume hd
    exact le_csSup (areas_bddAbove n) ⟨A,hm,hi,by simpa only [DoubleCap.delta,
      Fintype.card_fin] using he.symm⟩

theorem conull_budget {n k : ℕ} [NeZero n] (hc : conullCover n k) :
    1 ≤ (k:ℝ) * alpha n := by
  obtain ⟨L,hm,hi,hfull⟩ := hc
  let μ : Measure (S n) := probability volume
  have he : (univ : Set (S n)) =ᵐ[μ] ⋃ i, L i := by
    filter_upwards [hfull] with x hx
    exact propext ⟨fun _ => mem_iUnion.mpr hx,fun _ => trivial⟩
  calc
    (1:ℝ) = μ.real univ := probReal_univ.symm
    _ = μ.real (⋃ i, L i) := measureReal_congr he
    _ ≤ ∑ i, μ.real (L i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin k, alpha n := Finset.sum_le_sum fun i _ =>
      le_csSup (areas_bddAbove n) ⟨L i,hm i,hi i,rfl⟩
    _ = (k:ℝ) * alpha n := by simp

theorem sphere_bound (n : ℕ) (hn : 7 ≤ n) :
    (capMass (n-2) (π/4))⁻¹ ≤ (sphereNumber n:ℝ) := by
  haveI : NeZero n := ⟨by omega⟩
  have h := conull_budget ((ordinary_transfer n _ hn).2.mp (sphere_minimum n))
  rw [alpha_eq_delta n (by omega)] at h
  rw [← one_div,div_le_iff₀ (cap_positive _ (by positivity) (by linarith [pi_pos]))]
  exact h

private theorem sin_inv_quarter : (sin (π/4))⁻¹ = √2 := by
  rw [sin_pi_div_four]
  apply inv_eq_of_mul_eq_one_right
  nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]

theorem delta_rate :
    Tendsto (fun n : ℕ => root n (capMass (n-2) (π/4))⁻¹) atTop (𝓝 (√2)) := by
  have h : (π:ℝ)/4 ≤ π/2 := by linarith [pi_pos]
  have e := (cap_limit (by positivity : 0 < π/4) h).inv₀ (sine_positive (by positivity) h).ne'
  rw [sin_inv_quarter] at e
  exact e.congr fun n => (Real.inv_rpow (cap_positive (n-2) (by positivity) h).le _).symm

private theorem sphere_upper {a : ℝ} (ha : √2 < a) :
    ∀ᶠ n in atTop, root n (sphereNumber n) < a := by
  have h : ContinuousAt (fun r => (sin r)⁻¹) (π/4) :=
    continuous_sin.continuousAt.inv₀ (sine_positive (by positivity) (by linarith [pi_pos])).ne'
  rw [← sin_inv_quarter] at ha
  obtain ⟨r,hr,hu,ha'⟩ := close_below (by positivity : 0 < π/4)
    (h.eventually (gt_mem_nhds ha))
  obtain ⟨C,hC,hcover⟩ := caps_eventually hr hu
  have e := cover_budget_limit hC hr (by linarith [pi_pos])
  filter_upwards [hcover,e.eventually (gt_mem_nhds ha')] with n hc he
  obtain ⟨k,hk,c,hcov⟩ := hc
  choose j hj using hcov
  have hcol : sphereColorable n k := by
    refine ⟨j,?_⟩
    intro x y eq
    have hy := hj y
    rw [← eq] at hy
    exact DoubleCap.open_caps_independent (c (j x)) x (hj x) y hy
  have hle : sphereNumber n ≤ k := Nat.sInf_le (s := {t | sphereColorable n t}) hcol
  exact (root_mono n (Nat.cast_nonneg (sphereNumber n))
    ((Nat.cast_le.mpr hle).trans hk)).trans_lt he

theorem sphere_rate :
    Tendsto (fun n : ℕ => (sphereNumber n:ℝ) ^ (n:ℝ)⁻¹) atTop (𝓝 (√2)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ ha => sphere_upper ha⟩
  intro a ha
  filter_upwards [delta_rate.eventually (lt_mem_nhds ha),eventually_ge_atTop 7] with n h hn
  exact h.trans_le (root_mono n
    (inv_nonneg.mpr (cap_positive _ (by positivity) (by linarith [pi_pos])).le)
    (sphere_bound n hn))

/-- Extended nonnegative reals allow unbounded growth. -/
theorem unit_rate :
    ENNReal.ofReal (√2) ≤
      liminf (fun n : ℕ => ENNReal.ofReal ((unitNumber n:ℝ) ^ (n:ℝ)⁻¹)) atTop := by
  have h := (ENNReal.tendsto_ofReal sphere_rate).liminf_eq
  rw [← h]
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (sphere_le_unit n)) (by positivity))

end FiniteBorsuk.RealSharp
end

/-!
# Square-root dimension scale and the exact exponential base
-/

noncomputable section
open Set Real Filter Topology

namespace FiniteBorsuk.RealSharp

private def width (d : ℕ) : ℕ := ⌊√2 * √(d:ℝ)⌋₊

/-- The order of the projector construction used for dimension d. -/
def orderAt (d : ℕ) : ℕ := width d - 1

theorem orderAt_fits (d : ℕ) : orderAt d * (orderAt d + 1) ≤ 2*d := by
  have hb : (width d:ℝ) ≤ √2 * √(d:ℝ) := Nat.floor_le (by positivity)
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg (width d)) hb 2
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),sq] at hs
  have h : width d * width d ≤ 2*d := by exact_mod_cast hs
  unfold orderAt
  cases hw : width d with
  | zero => simp
  | succ k =>
    rw [hw] at h
    exact (Nat.mul_le_mul_right (k+1) (Nat.le_succ k)).trans h

private theorem width_scale :
    Tendsto (fun d : ℕ => √2 * √(d:ℝ)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)

private theorem width_atTop : Tendsto width atTop atTop :=
  tendsto_nat_floor_atTop.comp width_scale

theorem orderAt_atTop : Tendsto orderAt atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [width_atTop.eventually_ge_atTop (k+1)] with d hd
  unfold orderAt
  omega

theorem orderAt_rate :
    Tendsto (fun d : ℕ => (orderAt d:ℝ) / √(d:ℝ)) atTop (𝓝 (√2)) := by
  have hd : Tendsto (fun d : ℕ => (√(d:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ((tendsto_nat_floor_div_atTop.comp width_scale).const_mul (√2)).sub hd
  rw [mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [width_atTop.eventually_ge_atTop 1,eventually_ge_atTop 1] with d hd hd'
  change √2 * ((width d:ℝ) / (√2 * √(d:ℝ))) - (√(d:ℝ))⁻¹ = _
  rw [orderAt, Nat.cast_sub hd, Nat.cast_one]
  have : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  field_simp

theorem sqrt_power : (√2) ^ (√2) = (2:ℝ) ^ (1/√2) := by
  have h : (1/(2:ℝ)) * √2 = 1/√2 := by
    rw [eq_div_iff (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  calc
    (√2) ^ (√2) = ((2:ℝ) ^ (1/(2:ℝ))) ^ (√2) := by rw [← Real.sqrt_eq_rpow]
    _ = (2:ℝ) ^ (1/√2) := by rw [← Real.rpow_mul (by norm_num),h]

/-- The displayed decimal in the rates corollary is correct to the
nearest ten-thousandth. Both comparisons reduce to integer arithmetic. -/
theorem sharp_decimal :
    (1.6325:ℝ) < 2 ^ (1/√2:ℝ) ∧ (2:ℝ) ^ (1/√2:ℝ) < 1.63255 := by
  have hl : (239/338:ℝ) < 1/√2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hu : (1/√2:ℝ) < 169/239 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · apply lt_trans _ (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hl)
    apply lt_of_pow_lt_pow_left₀ 338 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (239/338:ℝ) * ↑(338:ℕ) = ↑(239:ℕ) by norm_num, Real.rpow_natCast]
    rw [show (1.6325:ℝ) = 653/400 by norm_num,div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast (show (653:ℕ)^338 < 2^239 * 400^338 by decide +kernel)
  · apply lt_trans (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hu)
    apply lt_of_pow_lt_pow_left₀ 239 (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (169/239:ℝ) * ↑(239:ℕ) = ↑(169:ℕ) by norm_num, Real.rpow_natCast]
    norm_num

end FiniteBorsuk.RealSharp
end

/-!
# The three rates for ordinary colorings
-/

noncomputable section
open Set Real Filter Topology

namespace FiniteBorsuk.RealSharp

set_option maxHeartbeats 500000 in
/-- The partition convention on positive-diameter sets gives exactly the
metric graph predicate. Overlaps of the covering sets are allowed. -/
theorem borsuk_cover_iff (d k : ℕ) [NeZero k] :
    borsukColorable d k ↔ ∀ X : Set (E d), X.Finite → 0 < Metric.diam X →
      ∃ P : Fin k → Set (E d), (⋃ i, P i) = X ∧ ∀ i, Metric.diam (P i) < Metric.diam X := by
  constructor
  · intro h X hX hp
    obtain ⟨c,hc⟩ := h X hX
    let P (i : Fin k) := {x ∈ X | c x = i}
    have hsub (i) : P i ⊆ X := fun _ hx => hx.1
    refine ⟨P, ?_, ?_⟩
    · apply Set.Subset.antisymm (iUnion_subset hsub)
      exact fun x hx => mem_iUnion.mpr ⟨c x,hx,rfl⟩
    intro i
    rcases (P i).eq_empty_or_nonempty with he | he
    · simpa [he] using hp
    have hcompact := (hX.subset (hsub i)).isCompact
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ := (hcompact.prod hcompact).exists_isMaxOn (he.prod he)
      (show Continuous (fun p : E d × E d => dist p.1 p.2) from
        continuous_fst.dist continuous_snd).continuousOn
    have hu : Metric.diam (P i) ≤ dist x y := by
      apply Metric.diam_le_of_forall_dist_le dist_nonneg
      exact fun u hu v hv => isMaxOn_iff.mp hmax (u,v) ⟨hu,hv⟩
    apply hu.trans_lt
    by_cases e : x = y
    · simpa [e] using hp
    exact hc x hx.1 y hy.1 (hx.2.trans hy.2.symm) e
  intro h X hX
  by_cases hp : 0 < Metric.diam X
  · obtain ⟨P,hP,hsmall⟩ := h X hX hp
    have hs (i) : P i ⊆ X := hP ▸ subset_iUnion P i
    have hw (x : E d) : ∃ i, x ∈ X → x ∈ P i := by
      by_cases hx : x ∈ X
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (hP.symm ▸ hx : x ∈ ⋃ i, P i)
        exact ⟨i,fun _ => hi⟩
      exact ⟨0,fun h => (hx h).elim⟩
    choose c hc using hw
    refine ⟨c,?_⟩
    intro x hx y hy he _
    have hy' := hc y hy
    rw [← he] at hy'
    exact (Metric.dist_le_diam_of_mem (hX.subset (hs (c x))).isBounded
      (hc x hx) hy').trans_lt (hsmall (c x))
  refine ⟨fun _ => 0,?_⟩
  intro x hx y hy _ hne
  exact (hp ((dist_pos.mpr hne).trans_le
    (Metric.dist_le_diam_of_mem hX.isBounded hx hy))).elim

theorem borsukNumber_positive (d : ℕ) : 0 < finiteBorsukNumber d := by
  obtain ⟨c,_⟩ := borsuk_minimum d ∅ finite_empty
  exact Nat.zero_lt_of_lt (c 0).isLt

theorem orderAt_dimension (d : ℕ) : projectorDimension (orderAt d) ≤ d := by
  unfold projectorDimension
  have h := orderAt_fits d
  omega

theorem projected_rate :
    Tendsto (fun d : ℕ => (sphereNumber (orderAt d):ℝ) ^ (√(d:ℝ))⁻¹)
      atTop (𝓝 ((2:ℝ) ^ (1/√2:ℝ))) := by
  have h := (sphere_rate.comp orderAt_atTop).rpow orderAt_rate
    (Or.inl (show √2 ≠ 0 by positivity))
  rw [sqrt_power] at h
  apply h.congr'
  filter_upwards [orderAt_atTop.eventually_ge_atTop 1] with d hd
  have hp : (orderAt d:ℝ) ≠ 0 := by exact_mod_cast (show orderAt d ≠ 0 by omega)
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg _), ← mul_div_assoc,inv_mul_cancel₀ hp,one_div]

theorem finite_borsuk_rate :
    ENNReal.ofReal ((2:ℝ) ^ (1/√2:ℝ)) ≤
      liminf (fun d : ℕ => ENNReal.ofReal ((finiteBorsukNumber d:ℝ) ^ (√(d:ℝ))⁻¹)) atTop := by
  rw [← (ENNReal.tendsto_ofReal projected_rate).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [orderAt_atTop.eventually_ge_atTop 1] with d hd
  haveI : NeZero (orderAt d) := ⟨by omega⟩
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (sphere_le_borsuk (orderAt_dimension d))) (by positivity))

/-- In particular this is a lower bound along *all* sufficiently large
dimensions, with the strict decimal usable without taking a subsequence. -/
theorem eventually_decimal :
    ∀ᶠ d : ℕ in atTop, (1.6325:ℝ) ^ √(d:ℝ) < finiteBorsukNumber d := by
  filter_upwards [projected_rate.eventually (lt_mem_nhds sharp_decimal.1),
      orderAt_atTop.eventually_ge_atTop 1,eventually_ge_atTop 1] with d hd hn he
  haveI : NeZero (orderAt d) := ⟨by omega⟩
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1.6325) hd (Real.sqrt_pos.mpr hp)
  rw [Real.rpow_inv_rpow (Nat.cast_nonneg _) (by positivity)] at h
  exact h.trans_le (Nat.cast_le.mpr (sphere_le_borsuk (orderAt_dimension d)))

theorem growth_rates :
    Tendsto (fun n : ℕ => (sphereNumber n:ℝ) ^ (n:ℝ)⁻¹) atTop (𝓝 (√2)) ∧
    ENNReal.ofReal (√2) ≤
      liminf (fun n : ℕ => ENNReal.ofReal ((unitNumber n:ℝ) ^ (n:ℝ)⁻¹)) atTop ∧
    ENNReal.ofReal ((2:ℝ) ^ (1/√2:ℝ)) ≤
      liminf (fun d : ℕ => ENNReal.ofReal ((finiteBorsukNumber d:ℝ) ^ (√(d:ℝ))⁻¹)) atTop :=
  ⟨sphere_rate,unit_rate,finite_borsuk_rate⟩

end FiniteBorsuk.RealSharp
end
