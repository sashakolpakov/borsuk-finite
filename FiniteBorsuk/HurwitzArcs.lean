module

public import FiniteBorsuk.HurwitzMinor

/-!
# Quaternionic arc masks

We tie-break the Dirichlet cover by a fixed enumeration of rational
frequencies modulo the lattice. At radius N ≥ 5 two different lifts
of one center have disjoint arcs. For any fixed center and rescaled
displacement, even the competition from distinct centers eventually stops.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.Hurwitz.Arc
open Filter MeasureTheory
open scoped Quaternion Classical Topology

abbrev e := Quaternion.linearIsometryEquivTuple
abbrev Shift := Fin 4 → ℤ

def shift (k : Shift) : Arch := WithLp.toLp 2 (fun i => (k i : ℝ))

lemma shift_apply (k : Shift) (i) : shift k i = (k i : ℝ) := rfl

@[simp] lemma shift_zero : shift 0 = 0 := by ext i; simp [shift_apply]
lemma shift_add (k l : Shift) : shift (k+l) = shift k + shift l := by
  ext i
  simp [shift_apply]
lemma shift_sub (k l : Shift) : shift (k-l) = shift k - shift l := by
  ext i
  simp [shift_apply]
lemma shift_injective : Function.Injective shift := by
  intro k l h
  ext i
  have he := congrArg (fun z : Arch => z i) h
  simp only [shift_apply] at he
  exact_mod_cast he

lemma shift_mem (k : Shift) : e.symm (shift k) ∈ L := ⟨k 0,k 1,k 2,k 3,rfl⟩

lemma shift_exists {x : ℍ} (hx : x ∈ L) : ∃ k : Shift, e x = shift k := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  exact ⟨![a,b,c,d], by ext i; fin_cases i <;> rfl⟩

def α (i : Frequency) := (frequencies.a i)⁻¹ * frequencies.b i
def center (i : Frequency) := e (α i)
def height (i : Frequency) := ‖frequencies.a i‖

lemma height_one (i : Frequency) : 1 ≤ height i := frequencies.height_ge_one i
lemma height_pos (i : Frequency) : 0 < height i :=
  norm_pos_iff.mpr (frequencies.nonzero i)

def arc (N : ℕ) (i : Frequency) : Set Arch :=
  {θ | height i ≤ 2*N ∧ ‖θ - center i‖ * N * height i ≤ 2}

variable {N : ℕ}

lemma cover (hN : 0 < N) (θ : Arch) : ∃ i : Frequency, ∃ k : Shift, θ - shift k ∈ arc N i := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨a,ha,b,hb,ha₀,hr,hs,hd⟩ := dirichlet (e.symm θ) hN
  let r := a⁻¹*b
  let i : Frequency := ⟨residue r, (order_bound ha hb ha₀).1⟩
  have hc : r - α i ∈ L := by
    apply (QuotientAddGroup.eq_zero_iff _ (N := L.toAddSubgroup)).mp
    change residue (r - α i) = 0
    rw [map_sub,α,frequencies_residue]
    exact sub_self _
  have hle : height i ≤ ‖a‖ := by
    apply denominator_min (frequencies.integral_a i) (frequencies.integral_b i)
      (frequencies.nonzero i) (frequencies_reduced i) ha ha₀
    change a * α i ∈ O
    have he := O.mul_mem ha (L_le_O hc)
    rw [mul_sub, show a * r = b from mul_inv_cancel_left₀ ha₀ b] at he
    simpa using O.sub_mem hb he
  obtain ⟨k,hk⟩ := shift_exists hc
  refine ⟨i,k,hle.trans hs,?_⟩
  have hdiff : θ - shift k - center i = e (e.symm θ - r) := by
    rw [← hk,center,map_sub,map_sub,LinearIsometryEquiv.apply_symm_apply]
    abel
  rw [hdiff,LinearIsometryEquiv.norm_map]
  apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity))
  rw [mul_assoc]
  exact (le_div_iff₀ (mul_pos hn (norm_pos_iff.mpr ha₀))).mp hd

/-- Distinct lifted centers cannot be unusually close. -/
lemma separation {i j : Frequency} {k : Shift} (hne : center i - shift k ≠ center j) :
    1 ≤ ‖center i - shift k - center j‖ * height i * height j := by
  let y := frequencies.b i - frequencies.a i * e.symm (shift k)
  have hy : y ∈ O := O.sub_mem (frequencies.integral_b i)
    (O.mul_mem (frequencies.integral_a i) (L_le_O (shift_mem k)))
  have he : frequencies.a i * α j - y =
      -(frequencies.a i * e.symm (center i - shift k - center j)) := by
    rw [map_sub,map_sub,center,center,e.symm_apply_apply,e.symm_apply_apply,mul_sub,mul_sub,
      show frequencies.a i * α i = frequencies.b i from
        mul_inv_cancel_left₀ (frequencies.nonzero i) _]
    unfold y
    abel
  have hn : frequencies.a i * α j ≠ y := by
    apply sub_ne_zero.mp
    rw [he]
    apply neg_ne_zero.mpr
    apply mul_ne_zero (frequencies.nonzero i)
    exact (map_ne_zero_iff e.symm e.symm.injective).mpr (sub_ne_zero.mpr hne)
  have h : 1 / height j ≤ ‖frequencies.a i * α j - y‖ :=
    residual_spacing (frequencies.integral_a j) (frequencies.integral_b j)
      (frequencies.nonzero j) (frequencies.integral_a i) hy hn
  rw [he,norm_neg,norm_mul,LinearIsometryEquiv.norm_map,mul_comm,div_le_iff₀ (height_pos j)] at h
  exact h

def rank (i : Frequency) : ℕ := @Encodable.encode _ (Encodable.ofCountable _) i

private lemma rank_injective : Function.Injective rank :=
  @Encodable.encode_injective _ (Encodable.ofCountable _)

def cell (N : ℕ) (i : Frequency) : Set Arch :=
  {θ | θ ∈ arc N i ∧ ∀ j k, θ - shift k ∈ arc N j → rank i ≤ rank j}

theorem cell_cover (hN : 0 < N) (θ : Arch) : ∃ i : Frequency, ∃ k : Shift,
    θ - shift k ∈ cell N i := by
  obtain ⟨i,⟨k,hk⟩,hm⟩ := (measure rank).wf.has_min
    {i | ∃ l : Shift, θ - shift l ∈ arc N i} (cover hN θ)
  refine ⟨i,k,hk,fun j l hl => ?_⟩
  exact le_of_not_gt (hm j ⟨k+l,by rw [shift_add, ← sub_sub]; exact hl⟩)

theorem cell_unique (hN : 5 ≤ N) {i j : Frequency} {k l : Shift} {θ : Arch}
    (hi : θ - shift k ∈ cell N i) (hj : θ - shift l ∈ cell N j) : i = j ∧ k = l := by
  have h₁ := hi.2 j (l-k) (by rw [shift_sub,sub_sub_sub_cancel_right]; exact hj.1)
  have h₂ := hj.2 i (k-l) (by rw [shift_sub,sub_sub_sub_cancel_right]; exact hi.1)
  have h : i = j := rank_injective (le_antisymm h₁ h₂)
  subst j
  refine ⟨rfl,?_⟩
  have close (m : Shift) (hm : θ - shift m ∈ cell N i) :
      ‖θ - shift m - center i‖ * N ≤ 2 :=
    (le_mul_of_one_le_right (by positivity) (height_one i)).trans hm.1.2
  by_contra he
  have hd : 1 ≤ ‖shift (l-k)‖ := by
    rw [← LinearIsometryEquiv.norm_map e.symm]
    apply norm_ge_one (L_le_O (shift_mem _))
    rw [map_ne_zero_iff e.symm e.symm.injective,shift_sub]
    exact sub_ne_zero.mpr (shift_injective.ne (Ne.symm he))
  have ht := norm_sub_le (θ - shift k - center i) (θ - shift l - center i)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,← shift_sub] at ht
  linarith only [mul_le_mul_of_nonneg_right (hd.trans ht) (Nat.cast_nonneg (α := ℝ) N),
    close k hi, close l hj,show (5:ℝ) ≤ N by exact_mod_cast hN]

lemma measurable_arc (N : ℕ) (i : Frequency) : MeasurableSet (arc N i) := by
  by_cases h : height i ≤ 2*N
  · simp only [arc,h,true_and]
    exact (isClosed_le ((((continuous_id.sub continuous_const).norm).mul continuous_const).mul
      continuous_const) continuous_const).measurableSet
  · simp [arc,h]

lemma measurable_cell (N : ℕ) (i : Frequency) : MeasurableSet (cell N i) := by
  have he : cell N i = arc N i ∩ ⋂ j, ⋂ k : Shift,
      {θ : Arch | θ - shift k ∈ arc N j}ᶜ ∪ {θ : Arch | rank i ≤ rank j} := by
    ext θ
    simp only [cell,Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter,Set.mem_union,
      Set.mem_compl_iff,imp_iff_not_or]
  rw [he]
  refine (measurable_arc N i).inter (MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun k => MeasurableSet.union ?_ ?_)
  · exact (((measurable_id.sub_const (shift k)) (measurable_arc N j))).compl
  · by_cases h : rank i ≤ rank j <;> simp [h]

def point (N : ℕ) (i : Frequency) (t : Arch) := center i + ((N:ℝ)^2)⁻¹ • t

lemma point_continuous (N : ℕ) (i : Frequency) : Continuous (point N i) :=
  by unfold point; fun_prop

lemma point_dist (hN : 0 < N) (i : Frequency) (t : Arch) :
    ‖point N i t - center i‖ * N * N = ‖t‖ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [point,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

/-- The complex sum on each rational arc is controlled using this quaternion. -/
def perturbation (N : ℕ) (t : Arch) : ℍ := e.symm (((N:ℝ)^2)⁻¹ • t)

lemma point_eq (N : ℕ) (i : Frequency) (t : Arch) :
    e.symm (point N i t) = α i + perturbation N t := by
  rw [point,map_add,center,e.symm_apply_apply]
  rfl

lemma perturbation_size (hN : 0 < N) (t : Arch) :
    ‖t‖ = (N:ℝ)^2 * ‖perturbation N t‖ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [perturbation,LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

def mask (N : ℕ) (z : Frequency × Arch) : ℝ :=
  if point N z.1 z.2 ∈ cell N z.1 then 1 else 0

lemma mask_measurable (N : ℕ) : Measurable (mask N) := by
  apply measurable_from_prod_countable_right
  intro i
  exact Measurable.ite ((point_continuous N i).measurable (measurable_cell N i))
    measurable_const measurable_const

theorem eventually_mask_one (i : Frequency) (t : Arch) :
    ∀ᶠ N : ℕ in atTop, mask N (i,t) = 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (height i * (2*‖t‖+2))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with N hN hNM
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc : height i * (2*‖t‖+2) < N := hM.trans_le (Nat.cast_le.mpr hNM)
  have hd := point_dist hN i t
  have hu (j : Frequency) (k : Shift) (hm : point N i t - shift k ∈ arc N j) :
      center i - shift k = center j := by
    by_contra hne
    have hnear : ‖center i - point N i t‖ * N * height j ≤ 2*‖t‖ := by
      rw [norm_sub_rev]
      linarith only [hd,mul_le_mul_of_nonneg_left hm.1
        (show 0 ≤ ‖point N i t - center i‖ * N by positivity)]
    have hb : ‖center i - shift k - center j‖ * N * height j ≤ 2*‖t‖+2 := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (center i - shift k)
        (point N i t - shift k) (center j)
      rw [sub_sub_sub_cancel_right] at ht
      linarith only [hm.2,hnear,mul_le_mul_of_nonneg_right ht
        (mul_nonneg hn.le (height_pos j).le)]
    apply hc.not_ge
    linarith only [mul_le_mul_of_nonneg_right (separation hne) hn.le,
      mul_le_mul_of_nonneg_left hb (height_pos i).le]
  have same (j : Frequency) (k : Shift) (he : center i - shift k = center j) : j = i := by
    apply Frequency.ext
    rw [← frequencies_residue j, ← frequencies_residue i]
    change residue (α j) = residue (α i)
    have ha : α j = α i - e.symm (shift k) := by
      rw [← show e.symm (center j) = α j from e.symm_apply_apply _, ← he, map_sub,
        center,e.symm_apply_apply]
    rw [ha,map_sub,show residue (e.symm (shift k)) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr (shift_mem k),sub_zero]
  have hmem : point N i t ∈ cell N i := by
    constructor
    · obtain ⟨j,k,hk⟩ := cover hN (point N i t)
      have he := hu j k hk
      have heq := same j k he
      subst j
      have he' : shift k = 0 := sub_eq_self.mp he
      simpa only [he',sub_zero] using hk
    · intro j k hk
      have he := hu j k hk
      have heq := same j k he
      rw [heq]
  exact ite_eq_left hmem

theorem mask_tendsto (i : Frequency) (t : Arch) :
    Tendsto (fun N => mask N (i,t)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_mask_one i t).mono fun _ h => h.symm)

theorem masked_minor {s : Finset ℤ} {n : ℕ} {B : ℝ}
    (hN : 0 < N) (hs : ∀ k ∈ s, |(k:ℝ)| ≤ N)
    (v u : (Fin n → Fin 4 → s) → ℂ) (hv : ∀ x, ‖v x‖ ≤ B) (hu : ∀ y, ‖u y‖ ≤ B)
    (z : Frequency × Arch) :
    ‖mask N z * (boxSum N v u (e.symm (point N z.1 z.2))).re‖ ≤
      frequencies.minorArcBound (Real.sqrt (minorConstant n B)) n z := by
  rcases z with ⟨i,t⟩
  simp only [mask]
  split
  next hm =>
    have he : ‖perturbation N t‖ * N * ‖frequencies.a i‖ ≤ 2 := by
      have h := hm.1.2
      rw [point,add_sub_cancel_left] at h
      rw [perturbation,LinearIsometryEquiv.norm_map]
      exact h
    rw [one_mul,Real.norm_eq_abs,point_eq]
    exact (Complex.abs_re_le_norm _).trans
      (lattice_minor_arc hN i t hm.1.1 he (perturbation_size hN t) hs v u hv hu)
  rw [zero_mul,norm_zero,Family.minorArcBound]
  positivity

end FiniteBorsuk.Hurwitz.Arc
