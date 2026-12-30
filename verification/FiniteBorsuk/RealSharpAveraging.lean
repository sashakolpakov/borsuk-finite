import FiniteBorsuk.RealSharpLines
import LeanShadow.SphericalRotation
import FiniteBorsuk.RealSharpLaws
import FiniteBorsuk.Selection

/-!
# Haar averaging for finite sets of rational lines

This proves the lower bound in the finite transfer theorem directly
for every positive dimension. No cap theorem is used.
-/

noncomputable section
open MeasureTheory Set WithLp
open ShadowVerification ShadowVerification.Spherical ShadowVerification.OrthogonalHaar
open scoped Classical

namespace FiniteBorsuk.RealSharp

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Sphere (E n)

def areas (n : ℕ) [NeZero n] : Set ℝ :=
  {a | ∃ A : Set (S n), MeasurableSet A ∧ Avoids A A ∧ a = area volume A}

def alpha (n : ℕ) [NeZero n] : ℝ := sSup (areas n)

theorem areas_nonempty (n : ℕ) [NeZero n] : (areas n).Nonempty :=
  ⟨_,∅,MeasurableSet.empty,by simp [Avoids],rfl⟩

theorem areas_bddAbove (n : ℕ) [NeZero n] : BddAbove (areas n) := by
  refine ⟨1,?_⟩
  rintro _ ⟨A,_,_,rfl⟩
  exact area_le_one volume A

theorem alpha_nonneg (n : ℕ) [NeZero n] : 0 ≤ alpha n := by
  apply le_csSup (areas_bddAbove n)
  exact ⟨∅,MeasurableSet.empty,by simp [Avoids],by simp [area]⟩

variable {n : ℕ}

def vector (v : IV n) : E n := toLp 2 (fun i => (v i : ℝ))

theorem vector_ne_zero {v : IV n} (hv : v ≠ 0) : vector v ≠ 0 := by
  intro h
  apply hv
  funext i
  have hi : (v i : ℝ) = 0 := congrArg (fun x : E n => x i) h
  exact_mod_cast hi

def direction (v : IV n) (hv : v ≠ 0) : S n :=
  ⟨‖vector v‖⁻¹ • vector v,by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (vector_ne_zero hv))]⟩

theorem vector_dot (x y : IV n) : inner ℝ (vector x) (vector y) = (dot x y : ℝ) := by
  simp [vector,PiLp.inner_apply,Real.inner_apply,dot,mul_comm]

theorem direction_orthogonal {x y : IV n} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : dot x y = 0) :
    inner ℝ (direction x hx : E n) (direction y hy : E n) = 0 := by
  simp only [direction, inner_smul_left, inner_smul_right, vector_dot, h,
    Int.cast_zero, mul_zero]

variable [NeZero n]

/-- A measurable independent set is no larger than the independence
ratio of any finite nonempty set of integer vectors, even if several
vectors lie on the same line. -/
theorem area_le_ratio {s : Finset (IV n)} (hs : s.Nonempty) (hv : ∀ x ∈ s, x ≠ 0)
    (A : Set (S n)) (hA : MeasurableSet A) (hi : Avoids A A) :
    area volume A ≤ ratio s := by
  let x (i : s) := direction i.val (hv _ i.prop)
  let T (i : s) := (fun g => rotate g (x i)) ⁻¹' A
  have hpres (i : s) : MeasurePreserving (fun g => rotate g (x i))
      (haar (E n)) (probability volume) :=
    ⟨(rotate_continuous.comp (continuous_id.prodMk continuous_const)).measurable,
      SphericalRotation.orbit_map_probability volume _⟩
  have hT (i : s) : MeasurableSet (T i) := hA.preimage (hpres i).measurable
  let F (i : s) : OrthogonalHaar.Group (E n) → ℝ := (T i).indicator 1
  have hint (i : s) (_ : i ∈ Finset.univ) : Integrable (F i) (haar (E n)) :=
    (integrable_const (1 : ℝ)).indicator (hT i)
  have hm (i : s) : (∫ g, F i g ∂haar (E n)) = area volume A :=
    (integral_indicator_one (hT i)).trans
      ((hpres i).measureReal_preimage hA.nullMeasurableSet)
  have bound (g : OrthogonalHaar.Group (E n)) : ∑ i, F i g ≤ (indNumber s : ℝ) := by
    let I := Finset.univ.filter fun i => g ∈ T i
    let e : s ↪ IV n := Function.Embedding.subtype _
    have hsub : I.map e ⊆ s := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
      exact i.prop
    have hind : independent (I.map e) := by
      intro v h₁ w h₂ he
      obtain ⟨i,hi₁,rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨j,hj₁,rfl⟩ := Finset.mem_map.mp h₂
      have h : inner ℝ (rotate g (x i) : E n) (rotate g (x j) : E n) = 0 :=
        (rotate_inner _ _ _).trans (direction_orthogonal (hv _ i.prop) (hv _ j.prop) he)
      exact hi _ (Finset.mem_filter.mp hi₁).2 _ (Finset.mem_filter.mp hj₁).2 h
    have he : (∑ i, F i g) = (I.card : ℝ) := by
      simp only [F,Set.indicator_apply,Pi.one_apply,← Finset.sum_filter,
        Finset.sum_const,nsmul_eq_mul,mul_one,I]
    rw [he]
    have h := card_le_indNumber hsub hind
    rw [Finset.card_map] at h
    exact_mod_cast h
  have h := integral_mono (integrable_finsetSum _ hint)
    (integrable_const (indNumber s : ℝ)) bound
  rw [integral_finsetSum _ hint] at h
  rw [ratio,le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)),mul_comm]
  simpa only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,integral_const,
    probReal_univ,one_smul,Fintype.card_coe] using h

theorem lower_bound (n : ℕ) [NeZero n] : alpha n ≤ sInf (ratios n) := by
  apply le_csInf (ratios_nonempty n)
  rintro _ ⟨s,hs,rfl⟩
  apply csSup_le (areas_nonempty n)
  rintro _ ⟨A,hA,hi,rfl⟩
  exact area_le_ratio hs.1 hs.2.1 A hA hi

end FiniteBorsuk.RealSharp
end

/-!
# Fractional covers of a finite relation

Costs are exact totals of nonnegative weights on the independent
subsets. The infimum formulation avoids any separate LP attainment
argument. The probability space in the random covering lemma is
arbitrary, and in the application is an orthogonal group.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace FiniteBorsuk.RealSharp

variable {ι : Type*} [Fintype ι]

def free (R : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ R i j

def costs (R : ι → ι → Prop) : Set ℝ :=
  {c | ∃ w : Finset ι → ℝ, (∀ s, 0 ≤ w s) ∧
    (∀ s, ¬ free R s → w s = 0) ∧ (∀ i, 1 ≤ ∑ s, if i ∈ s then w s else 0) ∧
    c = ∑ s, w s}

def fractional (R : ι → ι → Prop) : ℝ := sInf (costs R)

theorem costs_bddBelow (R : ι → ι → Prop) : BddBelow (costs R) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w,hw,_,_,rfl⟩
  exact Finset.sum_nonneg fun s _ => hw s

theorem fractional_le {R : ι → ι → Prop} {c : ℝ} (hc : c ∈ costs R) : fractional R ≤ c :=
  csInf_le (costs_bddBelow R) hc

theorem cover_sum {R : ι → ι → Prop} {c : ℝ} (hc : c ∈ costs R) {k : ℕ}
    (hk : ∀ s : Finset ι, free R s → s.card ≤ k) :
    (Fintype.card ι : ℝ) ≤ (k : ℝ) * c := by
  obtain ⟨w,hw,h0,hm,rfl⟩ := hc
  calc
    (Fintype.card ι : ℝ) = ∑ _ : ι, (1:ℝ) := by simp
    _ ≤ ∑ i : ι, ∑ s, if i ∈ s then w s else 0 :=
      Finset.sum_le_sum fun i _ => hm i
    _ = ∑ s : Finset ι, (s.card : ℝ) * w s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter]
      simp
    _ ≤ (k : ℝ) * ∑ s, w s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases h : free R s
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk s h)) (hw s)
      · simp [h0 s h]

/-- Give each realized independent set its probability divided by `a`. -/
theorem costs_of_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R : ι → ι → Prop}
    {a : ℝ} (ha : 0 < a) (E : ι → Set Ω) (hm : ∀ i, MeasurableSet (E i))
    (hmass : ∀ i, μ.real (E i) = a)
    (hind : ∀ x i, x ∈ E i → ∀ j, x ∈ E j → ¬ R i j) : a⁻¹ ∈ costs R := by
  let row (x : Ω) := Finset.univ.filter fun i => x ∈ E i
  have hr (x : Ω) (i : ι) : i ∈ row x ↔ x ∈ E i := by simp [row]
  let T (s : Finset ι) := {x : Ω | row x = s}
  have ht (s) : MeasurableSet (T s) := by
    have he : T s = ⋂ i, if i ∈ s then E i else (E i)ᶜ := by
      ext x
      rw [mem_iInter]
      change row x = s ↔ _
      rw [Finset.ext_iff]
      exact forall_congr' fun i => by by_cases hi : i ∈ s <;> simp [hi,hr]
    rw [he]
    exact MeasurableSet.iInter fun i => by
      by_cases hi : i ∈ s <;> simp [hi, hm i]
  let F (s : Finset ι) := (T s).indicator (fun _ => (1:ℝ))
  have hint (s : Finset ι) (_ : s ∈ Finset.univ) : Integrable (F s) μ :=
    (integrable_const _).indicator (ht s)
  have hF (s : Finset ι) : (∫ x, F s x ∂μ) = μ.real (T s) :=
    integral_indicator_one (ht s)
  have hsum (g : Finset ι → ℝ) :
      ∑ s, g s * μ.real (T s) = ∫ x, g (row x) ∂μ := by
    have hg (s : Finset ι) (hs : s ∈ Finset.univ) : Integrable (fun x => g s * F s x) μ :=
      (hint s hs).const_mul _
    simp_rw [← hF,← integral_const_mul]
    rw [← integral_finsetSum _ hg]
    apply integral_congr_ae
    filter_upwards with x
    simp [F, T, Set.indicator_apply]
  refine ⟨fun s => μ.real (T s) / a, fun _ => div_nonneg measureReal_nonneg ha.le,
    fun s hs => ?_, fun i => ?_, ?_⟩
  · have he : T s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hs
      rw [← show row x = s from hx]
      exact fun i hi j hj => hind x i ((hr x i).mp hi) j ((hr x j).mp hj)
    simp [he]
  · have h := hsum (fun s => if i ∈ s then 1 else 0)
    have hi : ∑ s, (if i ∈ s then μ.real (T s) else 0) = a := by
      simpa [ite_mul] using
        (h.trans (show (∫ x, if i ∈ row x then (1:ℝ) else 0 ∂μ) = a by
          simp_rw [hr]
          exact (integral_indicator_one (hm i)).trans (hmass i)))
    have huv := congrArg (fun t : ℝ => t / a) hi
    apply le_of_eq
    simpa [Finset.sum_div,ite_div,div_self ha.ne'] using huv.symm
  · rw [← Finset.sum_div]
    have ht : ∑ s, μ.real (T s) = 1 := by simpa using hsum (fun _ => 1)
    rw [ht,one_div]

def integerEdge {n : ℕ} (s : Finset (IV n)) (x y : s) : Prop := dot x.val y.val = 0

theorem ratio_mul_cost {n : ℕ} {s : Finset (IV n)} (hs : s.Nonempty)
    {c : ℝ} (hc : c ∈ costs (integerEdge s)) : 1 ≤ ratio s * c := by
  have h : ∀ t : Finset s, free (integerEdge s) t → t.card ≤ indNumber s := by
    intro t ht
    let e : s ↪ IV n := Function.Embedding.subtype _
    have hi : independent (t.map e) := by
      intro v hv w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hw
      exact ht i hi j hj
    rw [← show (t.map e).card = t.card from Finset.card_map e]
    apply card_le_indNumber _ hi
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact i.prop
  have hb := cover_sum hc h
  rw [Fintype.card_coe] at hb
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)),one_mul]
  exact hb

end FiniteBorsuk.RealSharp
end

/-!
# The fractional part of the coloring corollary

The two finite suprema use separate choices of representatives.
The sphere supremum runs over all injective finite families of unit
vectors. Any omitted edges can only lower the fractional number.
-/

noncomputable section
open MeasureTheory Set ShadowVerification ShadowVerification.Spherical
open ShadowVerification.OrthogonalHaar
open scoped Classical Topology ENNReal

namespace FiniteBorsuk.RealSharp

variable {n : ℕ} [NeZero n]

theorem alpha_pos (n : ℕ) [NeZero n] : 0 < alpha n := by
  let u : S n := ⟨EuclideanSpace.single (0 : Fin n) (1:ℝ), by simp⟩
  let A := {p : S n × S n | inner ℝ (p.1 : E n) (p.2 : E n) ≠ 0}
  have hopen : IsOpen A := isOpen_ne_fun (by fun_prop) continuous_const
  have hu : (u,u) ∈ A := by simp [A,u,EuclideanSpace.inner_single_left]
  obtain ⟨V,W,hV,huV,hW,huW,h⟩ := mem_nhds_prod_iff'.mp (hopen.mem_nhds hu)
  have hi : Avoids (V ∩ W) (V ∩ W) := fun x hx y hy => h (show (x,y) ∈ V ×ˢ W from ⟨hx.1,hy.2⟩)
  apply lt_of_lt_of_le _ (le_csSup (areas_bddAbove n)
    (show area volume (V ∩ W) ∈ areas n from ⟨_, (hV.inter hW).measurableSet, hi, rfl⟩))
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  change ((volume.toSphere univ)⁻¹ • volume.toSphere) (V ∩ W) ≠ 0
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    ((hV.inter hW).measure_pos _ ⟨u,huV,huW⟩).ne'

def sphericalEdge {ι : Type} (x : ι → S n) (i j : ι) : Prop :=
  inner ℝ (x i : E n) (x j : E n) = 0

theorem rotation_weights {ι : Type} [Fintype ι] (x : ι → S n) {a : ℝ}
    (h : a ∈ areas n) (ha : 0 < a) : a⁻¹ ∈ costs (sphericalEdge x) := by
  obtain ⟨A,hA,hi,rfl⟩ := h
  have hp (i) : MeasurePreserving (fun g => rotate g (x i))
      (haar (E n)) (probability volume) :=
    ⟨(rotate_continuous.comp (continuous_id.prodMk continuous_const)).measurable,
      SphericalRotation.orbit_map_probability volume _⟩
  exact costs_of_events (haar (E n)) ha (fun i => (fun g => rotate g (x i)) ⁻¹' A)
    (fun i => hA.preimage (hp i).measurable)
    (fun i => (hp i).measureReal_preimage hA.nullMeasurableSet)
    (fun g i h₁ j h₂ e => hi _ h₁ _ h₂ ((rotate_inner _ _ _).trans e))

theorem fractional_upper {ι : Type} [Fintype ι] (x : ι → S n) :
    fractional (sphericalEdge x) ≤ (alpha n)⁻¹ := by
  by_contra! hn
  have hp := (inv_pos.mpr (alpha_pos n)).trans hn
  obtain ⟨a,ha,hb⟩ := exists_lt_of_lt_csSup (areas_nonempty n)
    ((inv_lt_comm₀ (alpha_pos n) hp).mp hn)
  have hpos := (inv_pos.mpr hp).trans hb
  exact (not_lt_of_ge (fractional_le (rotation_weights x ha hpos)))
    ((inv_lt_comm₀ hp hpos).mp hb)

/-- Fractional numbers on induced graphs of rational lines. -/
def rationalFractions (n : ℕ) : Set ℝ :=
  {c | ∃ s : Finset (IV n), representatives s ∧ c = fractional (integerEdge s)}

/-- Fractional numbers on induced finite sphere graphs. -/
def sphereFractions (n : ℕ) : Set ℝ :=
  {c | ∃ (ι : Type) (_ : Fintype ι) (x : ι → S n),
    Function.Injective x ∧ c = fractional (sphericalEdge x)}

theorem embed_representatives {s : Finset (IV n)} (hs : representatives s) :
    ∃ x : s → S n, Function.Injective x ∧ integerEdge s = sphericalEdge x := by
  let x (i : s) := direction i.val (hs.2.1 _ i.prop)
  refine ⟨x,?_,?_⟩
  · intro i j he
    apply Subtype.ext
    refine hs.2.2 _ i.prop _ j.prop (‖vector i.val‖ * ‖vector j.val‖⁻¹) ?_
    intro l
    have h := congrArg (fun v : S n => (v.val l : ℝ)) he
    change ‖vector i.val‖⁻¹ * (i.val l : ℝ) = ‖vector j.val‖⁻¹ * (j.val l : ℝ) at h
    rw [mul_assoc,← h,← mul_assoc,mul_inv_cancel₀
      (norm_ne_zero_iff.mpr (vector_ne_zero (hs.2.1 _ i.prop))),one_mul]
  · funext i j
    apply propext
    refine ⟨direction_orthogonal (hs.2.1 _ i.prop) (hs.2.1 _ j.prop),?_⟩
    intro h
    have hi := norm_ne_zero_iff.mpr (vector_ne_zero (hs.2.1 _ i.prop))
    have hj := norm_ne_zero_iff.mpr (vector_ne_zero (hs.2.1 _ j.prop))
    simpa [sphericalEdge,x,direction,inner_smul_left,inner_smul_right,
      vector_dot,hi,hj,integerEdge] using h

theorem rational_sub (n : ℕ) [NeZero n] : rationalFractions n ⊆ sphereFractions n := by
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨x,hx,e⟩ := embed_representatives hs
  exact ⟨s,inferInstance,x,hx,congrArg fractional e⟩

theorem fractional_lower {s : Finset (IV n)} (hs : representatives s) :
    (ratio s)⁻¹ ≤ fractional (integerEdge s) := by
  obtain ⟨x,_,e⟩ := embed_representatives hs
  obtain ⟨a,ha,hp⟩ := exists_lt_of_lt_csSup (areas_nonempty n) (alpha_pos n)
  have hn : (costs (integerEdge s)).Nonempty := by
    rw [e]
    exact ⟨_,rotation_weights x ha hp⟩
  have hpos := (alpha_pos n).trans_le ((lower_bound n).trans
    (csInf_le (show BddBelow (ratios n) from
      ⟨0,by rintro _ ⟨u,_,rfl⟩; exact ratio_nonneg u⟩) ⟨s,hs,rfl⟩))
  exact le_csInf hn fun _ hc => (inv_le_iff_one_le_mul₀' hpos).mpr (ratio_mul_cost hs.1 hc)

theorem fractional_of_transfer (ht : sInf (ratios n) = alpha n) :
    sSup (rationalFractions n) = (alpha n)⁻¹ ∧ sSup (sphereFractions n) = (alpha n)⁻¹ := by
  have hb : (alpha n)⁻¹ ∈ upperBounds (sphereFractions n) := by
    rintro _ ⟨ι,_,x,_,rfl⟩
    exact fractional_upper x
  obtain ⟨_,s,hs,_⟩ := ratios_nonempty n
  have hn : (rationalFractions n).Nonempty := ⟨_,s,hs,rfl⟩
  have hu := csSup_le (hn.mono (rational_sub n)) hb
  have hq := csSup_le_csSup ⟨_,hb⟩ hn (rational_sub n)
  have hbq : BddAbove (rationalFractions n) := (show BddAbove (sphereFractions n)
    from ⟨_,hb⟩).mono (rational_sub n)
  have hl (s : Finset (IV n)) (hs : representatives s) :
      (ratio s)⁻¹ ≤ sSup (rationalFractions n) :=
    (fractional_lower hs).trans (le_csSup hbq ⟨s,hs,rfl⟩)
  have hr (s : Finset (IV n)) (hs : representatives s) : 0 < ratio s :=
    (alpha_pos n).trans_le ((lower_bound n).trans (csInf_le
      ⟨0,by rintro _ ⟨u,_,rfl⟩; exact ratio_nonneg u⟩ ⟨s,hs,rfl⟩))
  have hp := (inv_pos.mpr (hr s hs)).trans_le (hl s hs)
  have hlo : (alpha n)⁻¹ ≤ sSup (rationalFractions n) := by
    rw [inv_le_comm₀ (alpha_pos n) hp, ← ht]
    apply le_csInf (ratios_nonempty n)
    rintro _ ⟨u,hu,rfl⟩
    exact (inv_le_comm₀ (hr u hu) hp).mp (hl u hu)
  exact ⟨le_antisymm (hq.trans hu) hlo,le_antisymm hu (hlo.trans hq)⟩

end FiniteBorsuk.RealSharp
end

/-!
# Simultaneous weak limits of all colors

Sample once into the finite discrete set of colors. All Boolean
marks are continuous images of the *same* law at both weak limits.
This supplies the conull covering assertion without selecting
a different subsequence for each color.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp
attribute [local instance] boolMetric

variable {Y V T : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {k : ℕ} [MeasurableSpace T]

def flag (i : Fin k) (x : Y × Fin k) : Y × Bool := (x.1,decide (x.2 = i))

omit [CompactSpace Y] [BorelSpace Y] [MeasurableSpace Y] in
theorem flag_continuous (i : Fin k) : Continuous (flag (Y := Y) i) :=
  continuous_fst.prodMk ((continuous_of_discreteTopology (f := fun x : Fin k => decide (x = i))).comp continuous_snd)

def painted {n : ℕ} [NeZero n] (x : Fin n → Y) (f : Fin n → Fin k) :
    ProbabilityMeasure (Y × Fin k) :=
  ProbabilityMeasure.map (⟨uniformOn (univ : Set (Fin n)), inferInstance⟩ :
    ProbabilityMeasure (Fin n)) (fun j => (x j,f j))

omit [CompactSpace Y] in
theorem painted_flag {n : ℕ} [NeZero n] (x : Fin n → Y) (f : Fin n → Fin k) (i : Fin k) :
    (painted x f).map (flag i) = sample x (Finset.univ.filter fun j => f j = i) := by
  apply Subtype.ext
  change ((uniformOn (univ : Set (Fin n))).map (fun j => (x j,f j))).map (flag i) =
    (uniformOn (univ : Set (Fin n))).map (mark x _)
  rw [Measure.map_map (flag_continuous _).measurable (measurable_of_finite _)]
  congr 1
  ext j <;> simp [mark,flag]

omit [CompactSpace Y] in
theorem flag_fst (Q : ProbabilityMeasure (Y × Fin k)) (i : Fin k) :
    (Q.map (flag i)).map Prod.fst = Q.map Prod.fst := by
  apply Subtype.ext
  change ((Q : Measure (Y × Fin k)).map (flag i)).map Prod.fst =
    (Q : Measure (Y × Fin k)).map Prod.fst
  rw [Measure.map_map measurable_fst (flag_continuous _).measurable]
  rfl

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
private theorem positive_mark (P : ProbabilityMeasure (Y × Bool)) :
    ∀ᵐ x ∂(P : Measure (Y × Bool)), x.2 = true → 0 < density P x.1 := by
  let Z := {y | density P y ≤ 0}
  have hm : MeasurableSet Z := measurableSet_le (density_measurable P) measurable_const
  have hz : selected P Z = 0 := by
    have h := density_integral P (Z.indicator (1 : Y → ℝ))
    have he : (fun y => density P y * Z.indicator (1 : Y → ℝ) y) = fun _ => 0 := by
      funext y
      by_cases hy : y ∈ Z
      · simp [le_antisymm (show density P y ≤ 0 from hy) (density_bounds P y).1]
      · rw [indicator_of_notMem hy,mul_zero]
    rw [he,integral_zero,integral_indicator_one hm] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h.symm |>.resolve_right (measure_ne_top _ _)
  rw [selected,Measure.map_apply measurable_fst hm,Measure.restrict_apply (measurable_fst hm)] at hz
  apply ae_iff.mpr
  apply measure_mono_null _ hz
  intro x hx
  exact ⟨le_of_not_gt fun h => hx (fun _ => h),Classical.byContradiction fun h =>
    hx (fun e => (h e).elim)⟩

omit [CompactSpace Y] in
theorem flags_cover (Q : ProbabilityMeasure (Y × Fin k)) :
    ∀ᵐ y ∂(Q.map Prod.fst : Measure Y), ∃ i, 0 < density (Q.map (flag i)) y := by
  have h (i : Fin k) : ∀ᵐ x ∂(Q : Measure (Y × Fin k)), (flag i x).2 = true →
      0 < density (Q.map (flag i)) x.1 :=
    ae_of_ae_map (μ := (Q : Measure (Y × Fin k)))
      (p := fun x => x.2 = true → 0 < density (Q.map (flag i)) x.1)
      (flag_continuous (Y := Y) i).measurable.aemeasurable (positive_mark (Q.map (flag i)))
  have hm : MeasurableSet {y | ∃ i, 0 < density (Q.map (flag i)) y} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (density_measurable _)
  apply (ae_map_iff measurable_fst.aemeasurable hm).mpr
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨x.2,hx x.2 (by simp [flag])⟩

variable {ν : Measure T} {K : T → BoundedContinuousFunction ((Y × Bool) × (Y × Bool)) ℝ}

private theorem extract_joint {μ : ProbabilityMeasure Y}
    {P : ℕ → ProbabilityMeasure (Y × Fin k)} {a : ℕ → T → ℝ} {g : T → ℝ}
    (hp : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ))
    (ha : ∀ᵐ t ∂ν, Tendsto (fun n => a n t) atTop (𝓝 1)) (hg : Integrable g ν)
    (hm : ∀ n i, AEStronglyMeasurable (fun t => a n t * pair K ((P n).map (flag i)) t) ν)
    (hb : ∀ n i, ∀ᵐ t ∂ν, ‖a n t * pair K ((P n).map (flag i)) t‖ ≤ g t)
    (hz : ∀ n i, ∫ t, a n t * pair K ((P n).map (flag i)) t ∂ν = 0) :
    ∃ Q : ProbabilityMeasure (Y × Fin k), Q.map Prod.fst = μ ∧
      ∀ i, ∫ t, pair K (Q.map (flag i)) t ∂ν = 0 := by
  obtain ⟨Q,φ,hφ,hQ⟩ := CompactSpace.tendsto_subseq P
  refine ⟨Q,tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ continuous_fst)
    (hp.comp hφ.tendsto_atTop),fun i => ?_⟩
  have H := pass_integral (K := K) (a := a ∘ φ)
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ (flag_continuous i))
    (ha.mono fun _ h => h.comp hφ.tendsto_atTop) hg (fun n => hm (φ n) i)
    (fun n => hb (φ n) i)
  apply tendsto_nhds_unique H
  simp only [Function.comp_apply,hz]
  exact tendsto_const_nhds

theorem joint_limit [NeZero k] {L : Lists Y V} {R : V → V → Prop}
    {μ : ProbabilityMeasure Y}
    (E : Estimates Prod.fst ν K (selections L R) μ)
    (col : ∀ j r, Fin (L.size j r + 1) → Fin k)
    (good : ∀ j r u v, u ≠ v → col j r u = col j r v →
      R (L.vector j r u) (L.vector j r v)) :
    ∃ Q : ProbabilityMeasure (Y × Fin k), Q.map Prod.fst = μ ∧
      ∀ i, ∫ t, pair K (Q.map (flag i)) t ∂ν = 0 := by
  let P (j r) := painted (L.point j r) (col j r)
  have hsel (j r) (i : Fin k) : selections L R j r ((P j r).map (flag i)) := by
    refine ⟨Finset.univ.filter (fun u => col j r u = i),?_,painted_flag _ _ _⟩
    exact fun u hu v hv h => good j r u v h
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hp (j) : Tendsto (fun r => (P j r).map Prod.fst) atTop (𝓝 (E.level j)) := by
    have e (r) : (P j r).map Prod.fst = E.full j r :=
      (flag_fst (P j r) 0).symm.trans (E.projection j r _ (hsel j r 0))
    simp_rw [e]
    exact E.riemann j
  choose Q hQ hz using fun j =>
    extract_joint (K := K) (hp j) (E.fixed j) (E.minor_int j)
      (fun r i => (E.minor_bound _ _ _ (hsel j r i)).1)
      (fun r i => (E.minor_bound _ _ _ (hsel j r i)).2)
      (fun r i => E.count _ _ _ (hsel j r i))
  have hπ : Tendsto (fun j => (Q j).map Prod.fst) atTop (𝓝 μ) := by
    simp_rw [hQ]
    exact E.congruence
  have hb (j i) := E.major_bound j ((Q j).map (flag i)) ((flag_fst _ _).trans (hQ j))
  refine extract_joint (P := Q) (K := K) (a := fun _ _ => 1) hπ
    (Eventually.of_forall fun _ => tendsto_const_nhds) E.major_int ?_ ?_ ?_
  · intro j i
    simpa using (hb j i).1
  · intro j i
    simpa using (hb j i).2
  · intro j i
    simpa using hz j i

end FiniteBorsuk.RealSharp
end
