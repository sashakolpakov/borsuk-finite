import FiniteBorsuk.HeightArcSummation

/-!
The integrated minor-arc estimate with the manuscript normalization.
The Dirichlet parameter D need not be rounded in any particular way.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open MeasureTheory Set Filter RealTransfer.Arc PointCount Configuration
open scoped Classical
attribute [local instance] Sieve.vectorEq

structure ArcBounds (A B : Finset Vector9) (N s ρ : ℝ) (T D : ℕ) : Prop where
  hn : 0 < N
  hs : 0 < s
  hρ : 0 < ρ
  size : 1 ≤ s*N
  lo : 2*s*N ≤ D
  hi : (D:ℝ) ≤ 3*s*N
  window : 10*T < D
  pos : 0 < T
  first : ∃ c : Fin 9 → ℝ, ∀ x ∈ A, ∀ i, |(x i : ℝ)/N - c i| ≤ 1.005*s
  second : ∃ c : Fin 9 → ℝ, ∀ y ∈ B, ∀ i, |(y i : ℝ)/N - c i| ≤ 1.005*s
  first_mass : (A.card:ℝ) ≤ 5*s^9*ρ*N^9
  second_mass : (B.card:ℝ) ≤ 5*s^9*ρ*N^9

def cut (T : ℕ) (s : ℝ) (r : Center) :=
  if r.val.den ≤ T then band T s r else ∅

def windowSum (T : ℕ) (s : ℝ) (F : Center → ℝ → ℂ) :=
  ∑ r ∈ upTo T, ∫ t in band T s r, F r t

def central (A B : Finset Vector9) (N ρ : ℝ) (r : Center) (t : ℝ) :=
  scaledSum A B N ρ (zoom N r t)

def minorCost (s ρ : ℝ) (T : ℕ) := budget (10^21*s^16/ρ) T

theorem measurable_cut (T : ℕ) (s : ℝ) (r : Center) : MeasurableSet (cut T s r) := by
  unfold cut
  split
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

theorem window_extended {T D : ℕ} (h : T ≤ D) (s : ℝ) (F : Center → ℝ → ℂ) :
    windowSum T s F = ∑ r ∈ upTo D, ∫ t in cut T s r, F r t := by
  have h₁ : upTo T ⊆ upTo D := fun r hr => (mem_upTo _ _).mpr (((mem_upTo _ _).mp hr).trans h)
  refine Eq.trans ?_ (Finset.sum_subset h₁ (f:=fun r => ∫ t in cut T s r, F r t) ?_)
  · exact Finset.sum_congr rfl fun r hr => by rw [cut,ite_eq_left ((mem_upTo _ _).mp hr)]
  · intro r _ hr
    rw [cut,ite_eq_right (mt (mem_upTo _ _).mpr hr),setIntegral_empty]

variable {A B : Finset Vector9} {N s ρ t : ℝ} {D T : ℕ} {r : Center}

theorem central_continuous (A B : Finset Vector9) (N ρ : ℝ) (r : Center) :
    Continuous (central A B N ρ r) :=
  (scaled_continuous A B N ρ).comp (show Continuous (zoom N r) by unfold zoom; fun_prop)

theorem ArcBounds.point (b : ArcBounds A B N s ρ T D) (ht : t ∈ zone D N r) :
    ((r.val.den:ℝ)*(1+s^2*|t|))^9 * ‖central A B N ρ r t‖^2 ≤
      (5 * 90^9 * s^18 / ρ)^2 := by
  obtain ⟨c,hc⟩ := b.first
  obtain ⟨c',hc'⟩ := b.second
  have cop : IsCoprime (r.val.den : ℤ) r.val.num :=
    IsCoprime.symm (Int.isCoprime_iff_nat_coprime.mpr r.val.reduced)
  have he : zoom N r t = (r.val.num:ℝ)/r.val.den + t/N^2 := by rw [zoom,Rat.cast_def]
  have e := minor_scaled b.hn b.size b.lo b.hi r.val.den_pos (zone_arc ht).1 cop
    he (zone_arc ht).2 c c' hc hc' b.first_mass b.second_mass
  have hn := b.hn
  have hp := b.hρ
  rw [central,scaledSum,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (by positivity : 0 ≤ ρ*N^9),div_pow,← mul_div_assoc]
  exact (div_le_div_of_nonneg_right e (by positivity)).trans_eq (by field_simp)

private theorem height_big (hs : 0 < s) (h : t ∉ cut T s r) :
    topQ T r.val.den ≤ (r.val.den:ℝ)*(1+s^2*|t|) := by
  rw [topQ,Nat.cast_max]
  have hq : (r.val.den:ℝ) ≤ (r.val.den:ℝ)*(1+s^2*|t|) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  refine max_le ?_ hq
  by_cases e : r.val.den ≤ T
  · rw [cut,ite_eq_left e,band,mem_Icc,← abs_le] at h
    have hq' : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
    have hu := (div_lt_iff₀ (by positivity : 0 < r.val.den*s^2)).mp
      (lt_of_not_ge h)
    linarith
  · exact (Nat.cast_le.mpr (lt_of_not_ge e).le).trans hq

private theorem cap (b : ArcBounds A B N s ρ T D)
    (ht : t ∈ zone D N r \ cut T s r) :
    ‖central A B N ρ r t‖ ≤
      (2*(5*90^9*s^18/ρ) / (topQ T r.val.den ^ 4 * Real.sqrt (topQ T r.val.den))) *
      (1 + ((r.val.den*s^2/topQ T r.val.den)*t)^2)⁻¹ := by
  have hq : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
  have hq' : 0 < topQ T r.val.den := Nat.cast_pos.mpr (lt_max_of_lt_left b.pos)
  have hp := b.hρ
  refine point_compare hq' (height_big b.hs ht.2) (norm_nonneg _) (by positivity) (b.point ht.1) ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r.val.den*s^2/topQ T r.val.den),
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hq'.le
  linarith

private theorem cut_error (b : ArcBounds A B N s ρ T D) (r : Center) :
    ‖∫ t in zone D N r \ cut T s r, central A B N ρ r t‖ ≤
      allowance (40*90^9*s^16/ρ) T r.val.den := by
  let a := topQ T r.val.den
  have ha : 0 < a := Nat.cast_pos.mpr (lt_max_of_lt_left b.pos)
  have hq : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
  have hs := b.hs
  have hp := b.hρ
  let k := (r.val.den:ℝ)*s^2/a
  let l := 2*(5*90^9*s^18/ρ) / (a ^ 4 * Real.sqrt a)
  have hk : 0 < k := by unfold k; positivity
  have hl : 0 ≤ l := by unfold l; positivity
  let G := fun t => l * (1 + (k*t)^2)⁻¹
  have hi : Integrable G := (integrable_inv_one_add_mul_sq hk.ne').const_mul l
  have hu : MeasurableSet (zone D N r \ cut T s r) :=
    (measurable_zone _ _ _).diff (measurable_cut _ _ _)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      hi.integrableOn ((ae_restrict_mem hu).mono (fun _ ht => cap b ht))).trans
      ((setIntegral_le_integral hi (Eventually.of_forall fun t => show 0 ≤ G t by
        unfold G; positivity)).trans ?_))
  unfold G
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq,abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.pi_lt_four.le) hk.le) hl).trans_eq ?_
  unfold l k allowance a
  unfold a at ha
  field_simp; ring

theorem minor_total {A B : List Vector9} (hA : A.Sublist Paper.A)
    (hB : B.Sublist Paper.A) (b : ArcBounds A.toFinset B.toFinset N s ρ T D) :
    ‖(rectangle (Records.orth id) A B : ℂ) / (((ρ^2*N^16:ℝ):ℂ)) -
      windowSum T s (central A.toFinset B.toFinset N ρ)‖ ≤ minorCost s ρ T := by
  let F := central A.toFinset B.toFinset N ρ
  have hD : 0 < D := Nat.zero_lt_of_lt b.window
  have hTD : T ≤ D := by have h := b.window; omega
  rw [exact_dissection hA hB hD b.hn,window_extended hTD]
  let G := fun r : Center => ∫ t in zone D N r \ cut T s r, F r t
  have E (r : Center) :
      (∫ t in zone D N r, F r t) - (∫ t in cut T s r, F r t) = G r := by
    apply (setIntegral_sdiff (measurable_cut _ _ _) ?_ ?_).symm
    · exact (central_continuous _ _ _ _ _).integrableOn_Icc.mono_set
        (zone_bounded hD b.hn _)
    · unfold cut
      split
      · exact band_subset b.hn b.hs b.hi b.window ‹_›
      · exact Set.empty_subset _
  change ‖(∑ r ∈ upTo D, ∫ t in zone D N r, F r t) -
    (∑ r ∈ upTo D, ∫ t in cut T s r, F r t)‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [E]
  have hp := b.hρ
  refine (sum_allowance G b.pos hTD (b:=40*90^9*s^16/ρ)
    (by positivity) (fun r _ => cut_error b r)).trans ?_
  unfold minorCost budget
  rw [← mul_div_assoc, ← mul_div_assoc]
  rw [← mul_assoc,← mul_assoc]
  gcongr
  norm_num

end FiniteBorsuk.HeightArc
