import FiniteBorsuk.RankCapConcrete

/-!
# The extra color at complex equality

An almost-everywhere cover by at most 2^(n-1) independent sets
would have to consist of open caps, disjoint up to null sets.
Their centers would be pairwise orthogonal in complex n-space.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace FiniteBorsuk.RankCap

section Measure

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι]

private theorem cover_tight (A : ι → Set X) (hA : ∀ᵐ x ∂μ, ∃ i, x ∈ A i)
    {c : ℝ} (hc : (Fintype.card ι:ℝ) * c ≤ 1) (hf : ∀ i, μ.real (A i) ≤ c) :
    ∀ i, μ.real (A i) = c := by
  have hu : (⋃ i, A i) =ᵐ[μ] (univ : Set X) := by
    filter_upwards [hA] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => mem_iUnion.mpr hx⟩
  have hi := measureReal_iUnion_fintype_le (μ:=μ) A
  rw [measureReal_congr hu,probReal_univ] at hi
  have h := Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => hf i)
  have he : (∑ i, μ.real (A i)) = ∑ _ : ι, c := by
    apply le_antisymm (Finset.sum_le_sum (fun i _ => hf i))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hc.trans hi
  exact fun i => h.mp he i (Finset.mem_univ _)

private theorem null_overlap (A : ι → Set X) (hm : ∀ i, MeasurableSet (A i))
    (hA : ∀ᵐ x ∂μ, ∃ i, x ∈ A i)
    {c : ℝ} (hc : (Fintype.card ι:ℝ)*c ≤ 1) (hf : ∀ i, μ.real (A i) ≤ c)
    {i j : ι} (hij : i ≠ j) : μ.real (A i ∩ A j) = 0 := by
  classical
  let B (l : ι) := if l = i then A i \ A j else A l
  have hb : ∀ᵐ x ∂μ, ∃ l, x ∈ B l := by
    filter_upwards [hA] with x hx
    obtain ⟨l,hl⟩ := hx
    by_cases hh : l = i
    · subst l
      by_cases hj : x ∈ A j
      · exact ⟨j,by simpa [B,hij.symm] using hj⟩
      · exact ⟨i,by simp [B,hl,hj]⟩
    · exact ⟨l,by simpa [B,hh] using hl⟩
  have he := cover_tight B hb hc (fun l => (measureReal_mono
    (show B l ⊆ A l by unfold B; split <;> grind)).trans (hf l)) i
  have hsum := measureReal_inter_add_sdiff (μ:=μ) (s:=A i) (hm j)
  rw [show B i = A i \ A j by simp [B]] at he
  linarith [hf i,measureReal_nonneg (μ:=μ) (s:=A i ∩ A j)]

end Measure

variable {n : ℕ} [NeZero n] [Fact (3 ≤ n)]
local notation "E" => V ℂ n
local notation "S" => U ℂ n
local notation "σ" => angular ℂ n

def openCap (e : S) := {x : S | 1/2 < ‖H e.val x.val‖^2}

theorem isOpen_openCap (e : S) : IsOpen (openCap e) :=
  isOpen_lt continuous_const (continuous_proj_sq _)

theorem intersect_caps (x y : S) (h : H x.val y.val ≠ 0) :
    (openCap x ∩ openCap y).Nonempty := by
  let q := H y.val x.val
  let r := ‖q‖
  have hr : 0 < r := norm_pos_iff.mpr (by
    intro hz
    apply h
    rw [← H_star y.val,show H y.val x.val = 0 from hz,star_zero])
  let z := r • x.val + turn q y.val
  have hi : ⟪x.val,turn q y.val⟫ = r^2 := by
    rw [real_inner_comm,←inner_turn]; exact real_inner_self_eq_norm_sq q
  have hn : ‖z‖^2 = 2*r^2*(1+r) := by
    unfold z
    rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg hr.le,real_inner_smul_left,hi,
      turn_length, mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property]
    change _ + _ + 1^2*r^2 = _
    ring
  have hx : H x.val z = (r+r^2) • (1:ℂ) := by
    unfold z
    rw [H_add,hs_right,H_self,H_turn,← H_star y.val,mem_sphere_zero_iff_norm.mp x.property,
      one_pow,one_smul]
    change r • (1:ℂ) + star q * q = _
    rw [Scalars.sq,add_smul]
  have hy : H y.val z = (r+1) • q := by
    unfold z
    rw [H_add,hs_right,H_turn,H_self,mem_sphere_zero_iff_norm.mp y.property,one_pow,
      one_smul,one_mul,add_smul,one_smul]
  have hpos : 0 < r^3*(1+r) := by positivity
  have he (u : S) (w : S) (hw : z = ‖z‖ • w.val) (hu : ‖H u.val z‖^2 = (r+r^2)^2) :
      w ∈ openCap u := by
    change 1/2 < ‖H u.val w.val‖^2
    conv_lhs at hu => rw [hw,hs_right,norm_smul,norm_norm,mul_pow,hn]
    by_contra! hneg
    nlinarith only [hu,hpos,mul_le_mul_of_nonneg_left hneg (by positivity : 0 ≤ 2*r^2*(1+r))]
  obtain ⟨w,hw⟩ := normalized_exists z
  refine ⟨w,he x w hw ?_,he y w hw ?_⟩
  · rw [hx,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (by positivity)]
  · rw [hy,norm_smul,Real.norm_of_nonneg (by positivity)]
    change ((r+1)*r)^2 = _
    ring

private theorem complex_count (n : ℕ) (hn : 3 ≤ n) : n < 2^(n-1) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n+1-1 = n-1+1 by omega,pow_succ]
    omega

/-- The complex conull covering bound. Each set need only avoid
a uniform orthogonal pair almost surely. -/
theorem complex_cover {ι : Type} [Fintype ι] (a b : S) (hab : H a.val b.val = 0)
    (A : ι → Set S) (hm : ∀ i, MeasurableSet (A i)) (hA : ∀ᵐ x ∂σ, ∃ i, x ∈ A i)
    (hz : ∀ i, incidence a b (A i ×ˢ A i) = 0) : 2^(n-1) < Fintype.card ι := by
  by_contra! h
  let c := (1/2:ℝ)^(n-1)
  have hc : (Fintype.card ι:ℝ)*c ≤ 1 := by
    have h' : (Fintype.card ι:ℝ) ≤ (2:ℝ)^(n-1) := by exact_mod_cast h
    unfold c
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr h'
  have hf (i : ι) := (complex_single a b hab (A i) (hm i) (hz i)).1
  have he (i : ι) : ∃ e : S, A i =ᵐ[σ] openCap e :=
    (complex_single a b hab (A i) (hm i) (hz i)).2 (cover_tight A hA hc hf i)
  choose e he using he
  have hp : Pairwise (fun i j => H (e i).val (e j).val = 0) := by
    intro i j hij
    by_contra! hu
    have hn := null_overlap A hm hA hc hf hij
    have hi : A i ∩ A j =ᵐ[σ] openCap (e i) ∩ openCap (e j) := by
      filter_upwards [he i,he j] with x hx hy
      change (x ∈ A i ∧ x ∈ A j) = (_ ∧ _)
      rw [show (x ∈ A i) = _ from hx,show (x ∈ A j) = _ from hy]
    rw [measureReal_congr hi] at hn
    exact ((isOpen_openCap _).inter (isOpen_openCap _)).measure_ne_zero σ
      (intersect_caps _ _ hu) ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hn)
  have ho : Orthonormal ℂ (fun i => (e i).val) := by
    refine ⟨fun i => mem_sphere_zero_iff_norm.mp (e i).property,?_⟩
    intro i j hij
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply']
    exact hp hij
  have hr : Fintype.card ι ≤ n := by
    simpa only [V,finrank_euclideanSpace_fin] using ho.linearIndependent.fintype_card_le_finrank
  have h' := measureReal_iUnion_fintype_le (μ:=σ) A
  have hu : (⋃ i, A i) =ᵐ[σ] (univ : Set S) := by
    filter_upwards [hA] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => mem_iUnion.mpr hx⟩
  rw [measureReal_congr hu,probReal_univ] at h'
  have hlt : (Fintype.card ι:ℝ) < (2:ℝ)^(n-1) := by
    exact_mod_cast hr.trans_lt (complex_count _ Fact.out)
  have hsum := h'.trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_pow,one_pow,
    ← mul_div_assoc,mul_one] at hsum
  exact ((div_lt_one (by positivity)).mpr hlt).not_ge hsum

end FiniteBorsuk.RankCap
