import FiniteBorsuk.HeightArcGroup

/-!
Dirichlet dissection with two different scales. The covering cells
use D, while the Fourier parameter is N² times displacement from the
center. The result is a finite sum over reduced rational numbers,
including 0/1, for the actual ordered rectangle.
-/

noncomputable section
namespace FiniteBorsuk.HeightArc
open MeasureTheory Set RealTransfer.Arc PointCount Configuration
open scoped Classical
attribute [local instance] Sieve.vectorEq

def scaledSum (A B : Finset Vector9) (N ρ θ : ℝ) : ℂ :=
  localSum A B θ / ((ρ*N^9 : ℝ):ℂ)^2

def upTo (D : ℕ) : Finset Center := (Finset.Icc 1 D).biUnion exactOrder

theorem mem_order (q : ℕ) (r : Center) : r ∈ exactOrder q ↔ r.val.den = q := by
  rw [exactOrder,Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨(mem_centers (h ▸ r.val.den_pos) r).mpr (by rw [h]),h⟩⟩

theorem order_card (q : ℕ) : (exactOrder q).card ≤ q := by
  by_cases h : 0 < q
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (centers_card h)
  have he : exactOrder q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    exact h ((mem_order q r).mp hr ▸ r.val.den_pos)
  simp [he]

theorem mem_upTo (D : ℕ) (r : Center) : r ∈ upTo D ↔ r.val.den ≤ D := by
  rw [upTo,Finset.mem_biUnion]
  simp only [mem_order, Finset.mem_Icc]
  exact ⟨fun ⟨_,hq,e⟩ => e ▸ hq.2,fun h => ⟨_,⟨r.val.den_pos,h⟩,rfl⟩⟩

theorem upTo_zero : upTo 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun r h => (not_lt.mpr
    ((mem_upTo 0 r).mp h)) r.val.den_pos

theorem sum_succ {E : Type*} [AddCommMonoid E] (n : ℕ) (f : Center → E) :
    (∑ r ∈ upTo (n+1), f r) = (∑ r ∈ upTo n, f r) + ∑ r ∈ exactOrder (n+1), f r := by
  have h : upTo (n+1) = upTo n ∪ exactOrder (n+1) := by
    ext r
    rw [Finset.mem_union,mem_upTo,mem_upTo,mem_order]
    omega
  rw [h,Finset.sum_union]
  apply Finset.disjoint_left.mpr
  intro r h₁ h₂
  rw [mem_upTo] at h₁
  rw [mem_order] at h₂
  omega

def zoom (N : ℝ) (r : Center) (t : ℝ) := (r.val:ℝ) + t/N^2

def zone (D : ℕ) (N : ℝ) (r : Center) := zoom N r ⁻¹' cell D r.val

def width (T : ℕ) (s : ℝ) (q : ℕ) := (T:ℝ)/(q*s^2)
def band (T : ℕ) (s : ℝ) (r : Center) : Set ℝ :=
  Icc (-(width T s r.val.den)) (width T s r.val.den)

theorem measurable_zone (D : ℕ) (N : ℝ) (r : Center) : MeasurableSet (zone D N r) :=
  (cell_measurable _ _).preimage (show Measurable (zoom N r) by unfold zoom; fun_prop)

theorem zone_arc {D : ℕ} {N t : ℝ} {r : Center} (h : t ∈ zone D N r) :
    r.val.den ≤ D ∧ |t/N^2| * D * r.val.den ≤ 1 := by
  have e := cell_subset D r.val (show zoom N r t ∈ cell D r.val from h)
  simpa only [arc,Set.mem_ofPred_eq,zoom,add_sub_cancel_left] using e

theorem zone_bounded {D : ℕ} {N : ℝ} (hD : 0 < D) (hn : 0 < N) (r : Center) :
    zone D N r ⊆ Icc (-(N^2)) (N^2) := by
  intro t ht
  have h : |zoom N r t - r.val| ≤ 1 := by
    obtain ⟨hl,hu⟩ := cell_bounded hD r.val (show zoom N r t ∈ cell D r.val from ht)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [zoom,add_sub_cancel_left,abs_div,abs_of_nonneg (sq_nonneg N),div_le_one
    (by positivity : 0 < N^2)] at h
  exact abs_le.mp h

theorem band_subset {D T : ℕ} {N s : ℝ} (hn : 0 < N) (hs : 0 < s)
    (hu : (D:ℝ) ≤ 3*s*N) (hT : 10*T < D) {r : Center} (hq : r.val.den ≤ T) :
    band T s r ⊆ zone D N r := by
  have hq' : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
  have hqT : (r.val.den:ℝ) ≤ T := Nat.cast_le.mpr hq
  have hTD : 10*(T:ℝ) < D := by exact_mod_cast hT
  have hD : 0 < D := Nat.zero_lt_of_lt hT
  intro t ht
  have h := abs_le.mpr ht
  have h1 : (r.val.den:ℝ) * (|zoom N r t - r.val| * D * D + 1) < (D:ℝ) := by
    rw [zoom,add_sub_cancel_left,abs_div,abs_of_nonneg (sq_nonneg N)]
    calc
      _ ≤ r.val.den * (width T s r.val.den / N^2 * (3*s*N) * (3*s*N) + 1) := by
        have hw := (abs_nonneg _).trans h
        gcongr
      _ = 9*(T:ℝ) + r.val.den := by unfold width; field_simp; ring
      _ < _ := by linarith
  obtain ⟨q,hq'⟩ := cell_cover hD (zoom N r t)
  rw [unique_of_near (le_refl _) h1 hq'.1] at hq'
  exact hq'

private theorem zoom_integral (D : ℕ) (N : ℝ) (r : Center) (f : ℝ → ℂ) :
    (∫ t in zone D N r, f (zoom N r t)) = N^2 • ∫ θ in cell D r.val, f θ := by
  let F := fun u : ℝ => (cell D r.val).indicator f ((r.val:ℝ) + u)
  have e (t : ℝ) : (zone D N r).indicator (fun t => f (zoom N r t)) t = F (t/N^2) := by
    change _ = (cell D r.val).indicator f (zoom N r t)
    simp only [Set.indicator_apply, zone, Set.mem_preimage]
  rw [← integral_indicator (measurable_zone _ _ _)]
  simp_rw [e]
  rw [Measure.integral_comp_div F,abs_of_nonneg (sq_nonneg _)]
  unfold F
  rw [integral_add_left_eq_self,integral_indicator (cell_measurable _ _)]

theorem scaled_continuous (A B : Finset Vector9) (N ρ : ℝ) :
    Continuous (scaledSum A B N ρ) := (continuous_localSum A B).div_const _

theorem exact_dissection {A B : List Vector9} (hA : A.Sublist Paper.A)
    (hB : B.Sublist Paper.A) {D : ℕ} (hD : 0 < D) {N : ℝ} (hn : 0 < N) (ρ : ℝ) :
    (rectangle (Records.orth id) A B : ℂ) / (((ρ^2*N^16:ℝ):ℂ)) =
      ∑ r ∈ upTo D, ∫ t in zone D N r, scaledSum A.toFinset B.toFinset N ρ (zoom N r t) := by
  let f := scaledSum A.toFinset B.toFinset N ρ
  have hm := scaled_continuous A.toFinset B.toFinset N ρ
  have hp : Function.Periodic f 1 :=
    fun θ => congrArg (· / ((ρ*N^9:ℝ):ℂ)^2) (periodic_localSum _ _ θ)
  have hi : IntegrableOn f (⋃ r, periodCell D r) := by
    rw [periodCell_union hD]
    exact hm.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have e := (hasSum_integral_iUnion (periodCell_measurable D) (periodCell_disjoint D) hi).tsum_eq
  rw [periodCell_union hD] at e
  have u (r : Center) (hr : r ∉ upTo D) : (∫ θ in periodCell D r, f θ) = 0 := by
    rw [integral_periodCell hD hp (fun _ _ => hm.integrableOn_Icc)]
    have h : cell D r.val = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hr ((mem_upTo _ _).mpr hx.1.1))
    rw [h,setIntegral_empty]
  rw [tsum_eq_sum u] at e
  have z (r : Center) : (∫ t in zone D N r, f (zoom N r t)) =
      N^2 • ∫ θ in periodCell D r, f θ := by
    rw [zoom_integral,integral_periodCell hD hp (fun _ _ => hm.integrableOn_Icc)]
  change _ = ∑ r ∈ upTo D, ∫ t in zone D N r, f (zoom N r t)
  simp_rw [z]
  rw [← Finset.smul_sum,e]
  unfold f scaledSum
  rw [integral_div, integral_actual hA hB, Complex.real_smul]
  have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  by_cases h : (ρ:ℂ) = 0
  · simp [h]
  field_simp

end FiniteBorsuk.HeightArc
