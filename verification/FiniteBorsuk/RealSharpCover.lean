import FiniteBorsuk.RealSharpTransfer

/-!
# Coloring consequences of real transfer

The finite weights give the fractional identity. For ordinary colors
the joint weak limit has all Boolean flags on the same parameter law.
Choose one parameter for the whole family after proving that the
radial positivity sets cover almost surely.
-/

noncomputable section
open MeasureTheory Filter Set ShadowVerification ShadowVerification.Spherical
open FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp
variable {n k : ℕ}

/-- The infimum convention in the finite linear program agrees with
the minimum convention. A single feasible total bounds all coordinates
of every nonnegative competitor with no larger total. -/
theorem fractional_minimum {ι : Type*} [Fintype ι] {R : ι → ι → Prop}
    (hn : (costs R).Nonempty) : IsLeast (costs R) (fractional R) := by
  obtain ⟨c,w₀,hw₀,he₀,hc₀,ht⟩ := hn
  let W := Finset ι → ℝ
  let total (w : W) := ∑ s, w s
  let A := ⋂ s : {t // ¬free R t}, {w : W | w s.val = 0}
  let B := ⋂ i : ι, {w : W | 1 ≤ ∑ s, if i ∈ s then w s else 0}
  let V := Set.Icc (0 : W) (fun _ => c) ∩ (A ∩ B)
  have ha : IsClosed A := isClosed_iInter fun s =>
    isClosed_eq (continuous_apply s.val) continuous_const
  have hb : IsClosed B := by
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun s _ => by
      by_cases h : i ∈ s
      · simp only [if_pos h]; exact continuous_apply s
      · simp only [if_neg h]; exact continuous_const
  have hv : IsCompact V := isCompact_Icc.inter_right (ha.inter hb)
  have hm (w : W) (hw : ∀ s, 0 ≤ w s) (he : ∀ s, ¬free R s → w s = 0)
      (hc : ∀ i, 1 ≤ ∑ s, if i ∈ s then w s else 0) (ht' : total w ≤ c) : w ∈ V := by
    refine ⟨⟨hw,fun s => ?_⟩,mem_iInter.mpr (fun s => he _ s.prop),mem_iInter.mpr hc⟩
    exact (Finset.single_le_sum (fun t _ => hw t) (Finset.mem_univ s)).trans ht'
  have h₀ := hm w₀ hw₀ he₀ hc₀ ht.ge
  have hct : Continuous total := continuous_finsetSum _ fun s _ => continuous_apply s
  obtain ⟨w,hw,hmin⟩ := hv.exists_isMinOn ⟨w₀,h₀⟩ hct.continuousOn
  have hcost : total w ∈ costs R := ⟨w,hw.1.1,
    fun t he => mem_iInter.mp hw.2.1 ⟨t,he⟩,fun i => mem_iInter.mp hw.2.2 i,rfl⟩
  have hlo : total w ∈ lowerBounds (costs R) := by
    rintro _ ⟨u,hu,he,hc,rfl⟩
    rcases le_total (total u) c with h|h
    · exact hmin (hm u hu he hc h)
    · exact (hmin h₀).trans (ht.ge.trans h)
  have hwe : fractional R = total w :=
    le_antisymm (fractional_le hcost) (le_csInf ⟨_,hcost⟩ hlo)
  rw [hwe]
  exact ⟨hcost,hlo⟩

theorem fractional_transfer (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    sSup (rationalFractions n) = (alpha n)⁻¹ ∧ sSup (sphereFractions n) = (alpha n)⁻¹ :=
  fractional_of_transfer (finite_transfer n hn)

/-- All nonzero integer vectors may be used as vertices. Choosing one
presentation of each line gives a coloring of the lines and conversely
one can always pull a coloring back to every presentation. -/
def rationalColorable (n k : ℕ) : Prop :=
  ∃ c : {x : IV n // x ≠ 0} → Fin k, ∀ x y, c x = c y → dot x.val y.val ≠ 0

def sphereColorable (n k : ℕ) : Prop :=
  ∃ c : S n → Fin k, ∀ x y, c x = c y → inner ℝ (x : E n) (y : E n) ≠ 0

def conullCover (n k : ℕ) [NeZero n] : Prop :=
  ∃ L : Fin k → Set (S n), (∀ i, MeasurableSet (L i)) ∧ (∀ i, Avoids (L i) (L i)) ∧
    ∀ᵐ x ∂(probability (volume : Measure (E n))), ∃ i, x ∈ L i

theorem sphere_rational (hc : sphereColorable n k) : rationalColorable n k := by
  obtain ⟨c,h⟩ := hc
  exact ⟨fun x => c (direction _ x.prop), fun x y e hz =>
    h _ _ e (direction_orthogonal x.prop y.prop hz)⟩

theorem sphere_by_finite (h : ∀ V : Finset (S n), ∃ c : S n → Fin k,
    ∀ x ∈ V, ∀ y ∈ V, c x = c y → inner ℝ (x : E n) (y : E n) ≠ 0) :
    sphereColorable n k := by
  let Ed := {p : S n × S n // inner ℝ (p.1 : E n) (p.2 : E n) = 0}
  let U (e : Ed) := {f : S n → Fin k | f e.val.1 ≠ f e.val.2}
  have hclosed (e : Ed) : IsClosed (U e) := by
    let W := {p : Fin k × Fin k | p.1 ≠ p.2}
    have hc : Continuous (fun f : S n → Fin k => (f e.val.1, f e.val.2)) :=
      (continuous_apply e.val.1).prodMk (continuous_apply e.val.2)
    exact (Set.toFinite W).isClosed.preimage hc
  have hfinite (s : Finset Ed) : (⋂ e ∈ s, U e).Nonempty := by
    let V := s.image (fun e => e.val.1) ∪ s.image (fun e => e.val.2)
    obtain ⟨c,hc⟩ := h V
    refine ⟨c,mem_iInter₂.mpr fun e he => ?_⟩
    exact fun eq => hc _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
      _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)) eq e.prop
  obtain ⟨c,hc⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨c, fun x y e hz => mem_iInter.mp hc (⟨(x,y),hz⟩ : Ed) e⟩

set_option maxHeartbeats 600000 in
theorem conull_sphere [NeZero n] [NeZero k] (h : conullCover n k) : sphereColorable n k := by
  obtain ⟨L,_,hi,hfull⟩ := h
  apply sphere_by_finite
  intro V
  have hok (x : V) : ∀ᵐ g ∂OrthogonalHaar.haar (E n), ∃ i,
      OrthogonalHaar.rotate g x.val ∈ L i := by
    have hp : MeasurePreserving (fun g => OrthogonalHaar.rotate g x.val)
        (OrthogonalHaar.haar (E n)) (probability volume) :=
      ⟨(OrthogonalHaar.rotate_continuous.comp (continuous_id.prodMk continuous_const)).measurable,
        SphericalRotation.orbit_map_probability volume _⟩
    exact hp.quasiMeasurePreserving.ae (p := fun x => ∃ i, x ∈ L i) hfull
  obtain ⟨g,hg⟩ := (ae_all_iff.mpr hok).exists
  choose c hc using hg
  let f (x : S n) := if hx : x ∈ V then c ⟨x,hx⟩ else 0
  have hf (x) (hx : x ∈ V) : OrthogonalHaar.rotate g x ∈ L (f x) := by
    simpa [f,hx] using hc ⟨x,hx⟩
  refine ⟨f,?_⟩
  intro x hx y hy heq hz
  have h₁ := hf x hx
  rw [heq] at h₁
  exact hi _ _ h₁ _ (hf y hy) ((OrthogonalHaar.rotate_inner _ _ _).trans hz)

namespace System
open FiniteBorsuk.RealTransfer FiniteBorsuk.RealTransfer.System
variable [Dimension]

attribute [local instance] primeFact boolMetric ambientMetric ambientMeas
  residueTopology residueDiscrete digitsMetric digitsOpen

variable (A : System d) [MeasurableSpace A.Params] [BorelSpace A.Params]

abbrev mainLaw := A.target (radii (d-1))
abbrev angularMark (P : ProbabilityMeasure (Ambient × Bool)) :=
  (profile P A.continuous_chartPoint.measurable).fiber (radii (d-2) : Measure ℝ)

private theorem zero_pair_fibers (H : A.Formula)
    (P : ProbabilityMeasure (Ambient × Bool)) (hP : P.map Prod.fst = A.mainLaw)
    (hK : Integrable (pair (realKernel scale) P) (Measure.count.prod volume))
    (hzero : ∫ t, pair (realKernel scale) P t ∂Measure.count.prod volume = 0) :
    ∀ᵐ b ∂A.law, (A.angularMark P).left.pairs (A.angularMark P).right
      (OrthogonalIncidence.measure (axis 0) (axis 1)) b b = 0 := by
  have hp : MeasurePreserving A.chartPoint (A.polarLaw (radii (d-1)))
      (P.map Prod.fst : Measure Ambient) := hP.symm ▸ A.chart_preserving (radii (d-1))
  let I : A.Inversion (Measure.count.prod volume) (pair (realKernel scale) P)
      (score (weight Ambient) P) :=
    ⟨fun j => Prod.fst ⁻¹' cutoff j, fun j => measurable_fst (cutoff_measurable j),
      Eventually.of_forall fun z => eventually_cutoff z.1, hK, axis 0, axis 1, axes_orthogonal,
      profile P A.continuous_chartPoint.measurable, radii (d-1), radii (d-2), radii_ac _ _,
      fun j => (Finset.sum_congr rfl fun r _ => H P hP j r).trans
        (spectral_sum volume (pair (realKernel scale) P) hK j), profile_mass P hp⟩
  let J := I.incidence
  have hd := cutoff_diagonal J.continuous J.nonneg J.finite A.neighborhood_mass
    J.measurable J.exhaust J.integrable hzero J.inversion
  rw [J.diagonal_eq] at hd
  exact (integral_eq_zero_iff_of_nonneg_ae J.pairs_nonneg J.pairs_int).mp hd

private theorem cover_fibers (Q : ProbabilityMeasure (Ambient × Fin k))
    (hQ : Q.map Prod.fst = A.mainLaw) :
    ∀ᵐ b ∂A.law, ∀ᵐ x ∂probability (volume : Measure Eucl),
       ∃ i, 0 < (A.angularMark (Q.map (flag i))).eval (b,x) := by
  let ρ := (radii (d-1) : Measure ℝ)
  let σ := (radii (d-2) : Measure ℝ)
  let f (i : Fin k) := profile (Q.map (flag i)) A.continuous_chartPoint.measurable
  have hb : ∀ᵐ p ∂A.polarLaw (radii (d-1)), ∃ i, 0 < (f i).eval p := by
    have hc := flags_cover Q
    rw [hQ] at hc
    exact (A.chart_preserving (radii (d-1))).quasiMeasurePreserving.ae hc
  filter_upwards [Measure.ae_ae_of_ae_prod hb] with b hb'
  filter_upwards [Measure.ae_ae_of_ae_prod hb'] with x hx
  by_contra! h
  have hz (i : Fin k) : ∀ᵐ r ∂ρ, (f i).eval (b,x,r) = 0 := by
    have hσ : ((f i).fiber σ).eval (b,x) = 0 :=
      le_antisymm (h i) (((f i).fiber σ).bounds _).1
    have hρ := (f i).fiber_zero σ ρ (radii_ac _ _) (b,x) hσ
    have hi : Integrable (fun r => (f i).eval (b,x,r)) ρ :=
      Mark.integrable_bounded
        ((f i).measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun _ => (f i).bounds _)
    exact (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r => ((f i).bounds (b,x,r)).1) hi).mp hρ
  obtain ⟨r,⟨i,hi⟩,he⟩ := (hx.and (ae_all_iff.mpr hz)).exists
  exact hi.ne' (he i)

include A in
theorem transfer_colors [NeZero k] (h : rationalColorable d k) :
    conullCover d k := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨D,hD⟩ := A.major_proved
  let H := A.boxes scale_pos.le (A.level (radii (d-1)))
    (fun j => tendsto_of_digit_limits (D := Cube) (A.riemann_proved j))
    (A.congruence_limit (radii (d-1))) hD
  obtain ⟨E⟩ := H.build A.nonzero
  let col (j r : ℕ) (u : Fin (A.lists.size j r + 1)) := c ⟨_, A.nonzero j r u⟩
  obtain ⟨Q,hQ,hz⟩ := joint_limit E col (fun j r u v _ he => hc _ _ he)
  let f (i : Fin k) := A.angularMark (Q.map (flag i))
  let κ := OrthogonalIncidence.measure (axis 0) (axis 1)
  have he (i : Fin k) : (Q.map (flag i)).map Prod.fst = A.mainLaw := (flag_fst _ _).trans hQ
  have hp (i : Fin k) : ∀ᵐ b ∂A.law, (f i).left.pairs (f i).right κ b b = 0 :=
    A.zero_pair_fibers (A.formula_from_moments moment_formula) _ (he i)
      (H.last_integrable _ (he i)) (hz i)
  obtain ⟨b,hb,hall⟩ := ((A.cover_fibers Q hQ).and (ae_all_iff.mpr hp)).exists
  let U (i : Fin k) := {x : Angle | 0 < (f i).eval (b,x)}
  have hm (i) : MeasurableSet (U i) := measurableSet_lt measurable_const
    ((f i).measurable.comp (measurable_const.prodMk measurable_id))
  have hzero (i) : κ (U i ×ˢ U i) = 0 := by
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg
        (((f i).left).bounds (b,x)).1 (((f i).right).bounds (b,x)).1)
      ((f i).left.product_int (f i).right κ b)).mp (hall i)
    apply measure_mono_null _ (ae_iff.mp he)
    intro p hh
    exact (mul_pos (show 0 < (f i).eval (b,p.1) from hh.1)
      (show 0 < (f i).eval (b,p.2) from hh.2)).ne'
  refine ⟨fun i => HaarDensity.representative (U i),
    fun i => HaarDensity.representative_measurable (U i) (hm i),
    fun i => IncidenceRecovery.representatives_avoid _ _ axes_orthogonal _ _
      (hm i) (hm i) (hzero i),?_⟩
  have he (i) := HaarDensity.representative_ae volume (U i) (hm i) (axis 0)
  filter_upwards [hb, ae_all_iff.mpr he] with x hx hx'
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,?_⟩
  exact (iff_of_eq (hx' i)).mpr hi

end System

private theorem ordinary_positive (n k : ℕ) [NeZero n] [NeZero k] (hn : 7 ≤ n) :
    (rationalColorable n k ↔ sphereColorable n k) ∧
    (sphereColorable n k ↔ conullCover n k) := by
  have h : rationalColorable n k → conullCover n k := by
    letI : Dimension := ⟨n,hn⟩
    let A : System d := Classical.choice (RealTransfer.exists_system d_ge)
    let _ : MeasurableSpace A.Params := borel _
    let _ : BorelSpace A.Params := ⟨rfl⟩
    exact A.transfer_colors
  exact ⟨⟨fun hc => conull_sphere (h hc),sphere_rational⟩,
    ⟨fun hc => h (sphere_rational hc),conull_sphere⟩⟩

theorem ordinary_transfer (n k : ℕ) [NeZero n] (hn : 7 ≤ n) :
    (rationalColorable n k ↔ sphereColorable n k) ∧
    (sphereColorable n k ↔ conullCover n k) := by
  cases k with
  | succ k => exact ordinary_positive n (k+1) hn
  | zero =>
    have hr : ¬rationalColorable n 0 := by
      rintro ⟨c,_⟩
      exact Fin.elim0 (c ⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0)⟩)
    have hs : ¬sphereColorable n 0 := mt sphere_rational hr
    have hc : ¬conullCover n 0 := by
      rintro ⟨_,_,_,h⟩
      obtain ⟨_,i,_⟩ := h.exists
      exact Fin.elim0 i
    exact ⟨iff_of_false hr hs,iff_of_false hs hc⟩

end FiniteBorsuk.RealSharp
end
