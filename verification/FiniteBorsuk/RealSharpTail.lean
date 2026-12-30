module

public import FiniteBorsuk.RealSharpLines
public import FiniteBorsuk.Marked

/-!
# Passing from the two analytic limits to primitive samples

The order of limits matters. The error allowed in the list proportion
is fixed first, then the precision, and only then the radius.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FiniteBorsuk.Transfer
open scoped Classical

namespace FiniteBorsuk.RealSharp
attribute [local instance] boolMetric

variable {Y V : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {B T D : Type*} [MeasurableSpace T]
  [TopologicalSpace B] [MeasurableSpace B] [OpensMeasurableSpace B] [MeasurableSpace D]
  {a δ : ℝ}

/-- If an obstruction to a uniform bound persisted cofinally in
both indices, a subsequence in each limit would contradict the slice
bound at the last marked weak limit. -/
theorem eventual_proportion {L : Lists Y V} {R : V → V → Prop}
    (H : Inputs L R a T B D) (hδ : a < δ) :
    ∃ J, ∀ j ≥ J, ∃ N, ∀ r ≥ N, ∀ P, selections L R j r P → score (weight Y) P < δ := by
  by_contra! h
  choose j hj hn using h
  choose r hr P hP hm using hn
  let E := H.estimates
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have ht' (l) : Tendsto (r l) atTop atTop := tendsto_atTop_mono (hr l) tendsto_id
  have hp (l) : Tendsto (fun k => (P l k).map Prod.fst) atTop (𝓝 (E.level (j l))) := by
    have he : (fun k => (P l k).map Prod.fst) = E.full (j l) ∘ r l :=
      funext fun k => E.projection _ _ _ (hP l k)
    rw [he]
    exact (E.riemann _).comp (ht' l)
  have hmask (l) : ∀ᵐ t ∂H.ν, Tendsto (fun k => E.mask (j l) (r l k) t) atTop (𝓝 1) := by
    filter_upwards [E.fixed (j l)] with t h
    exact h.comp (ht' l)
  obtain ⟨Q,hQ,hδQ,hzero⟩ := two_limits (K := H.K) E.continuous hp hm hmask
    (fun l => E.minor_int (j l))
    (fun l k => (E.minor_bound _ _ _ (hP l k)).1)
    (fun l k => (E.minor_bound _ _ _ (hP l k)).2)
    (fun l k => E.count _ _ _ (hP l k)) (E.congruence.comp ht) E.major_int
    (fun l => E.major_bound (j l))
  let := H.finite
  let := H.prob
  obtain ⟨I⟩ := H.slices Q hQ
  exact hδ.not_ge (hδQ.trans (I.bound H.local_mass hzero))

variable {n : ℕ} (L : Lists Y (IV n))

def points (j r : ℕ) := Finset.univ.image (L.vector j r)

omit [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem points_card (j r : ℕ) (hi : Function.Injective (L.vector j r)) :
    (points L j r).card = L.size j r + 1 := by
  rw [points,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

omit [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem points_pos (j r : ℕ) : 0 < (points L j r).card := by
  apply Finset.card_pos.mpr
  exact ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

omit [BorelSpace Y] in
theorem indNumber_bound {j r : ℕ} (hi : Function.Injective (L.vector j r))
    (h : ∀ P, selections L (fun x y => dot x y ≠ 0) j r P → score (weight Y) P < δ) :
    (indNumber (points L j r) : ℝ) ≤ δ * (points L j r).card := by
  obtain ⟨t,ht,hit,he⟩ := indNumber_achieved (points L j r)
  let s := Finset.univ.filter fun i => L.vector j r i ∈ t
  have hs : t ⊆ s.image (L.vector j r) := by
    intro v hv
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp (ht hv)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi',hv⟩,rfl⟩
  have hsel : selections L (fun x y => dot x y ≠ 0) j r (sample (L.point j r) s) :=
    ⟨s,fun _ hx _ hy _ => hit _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2,rfl⟩
  have hh := h _ hsel
  rw [score_sample,div_lt_iff₀ (by positivity)] at hh
  rw [he,points_card L j r hi]
  refine le_trans ?_ hh.le
  exact_mod_cast (Finset.card_le_card hs).trans Finset.card_image_le

/-- A reusable upper-bound conclusion. The sample side conditions can
all be restricted to an iterated tail, including the sign convention. -/
theorem upper_from_inputs
    (H : Inputs L (fun x y => dot x y ≠ 0) a T B D) (ha : 0 ≤ a)
    (hi : ∀ j r, Function.Injective (L.vector j r))
    (hn : ∀ j r i, L.vector j r i ≠ 0)
    (hs : ∃ J, ∀ j ≥ J, ∀ r, ∀ x ∈ points L j r, ∀ y ∈ points L j r, x ≠ -y)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ J, ∀ j ≥ J, ∃ N, ∀ r ≥ N,
      ((points L j r).card : ℝ) - (primitive (points L j r)).card <
        ε * (points L j r).card) :
    sInf (ratios n) ≤ a := by
  by_contra! h
  let u := sInf (ratios n)
  have hu : 0 < u := ha.trans_lt h
  obtain ⟨b,hb,hbu⟩ := exists_between h
  obtain ⟨J₁,h₁⟩ := eventual_proportion H hb
  obtain ⟨J₂,h₂⟩ := hs
  obtain ⟨J₃,h₃⟩ := hl ((u-b)/u) (div_pos (sub_pos.mpr hbu) hu)
  let j := max (max J₁ J₂) J₃
  obtain ⟨N₁,hN₁⟩ := h₁ j (by unfold j; omega)
  obtain ⟨N₃,hN₃⟩ := h₃ j (by unfold j; omega)
  let r := max N₁ N₃
  have hn' : ∀ x ∈ points L j r, x ≠ 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hn j r i
  have her := mul_lt_mul_of_pos_left (hN₃ r (le_max_right _ _)) hu
  rw [← mul_assoc,mul_div_cancel₀ _ hu.ne'] at her
  obtain ⟨z,hz,hzu⟩ := primitive_ratio hn' (h₂ j (by unfold j; omega) r) hu
    (indNumber_bound L (hi j r) (hN₁ r (le_max_left _ _))) her
  apply hzu.not_ge
  exact csInf_le ⟨0,by rintro _ ⟨s,_,rfl⟩; exact ratio_nonneg s⟩ hz

end FiniteBorsuk.RealSharp
