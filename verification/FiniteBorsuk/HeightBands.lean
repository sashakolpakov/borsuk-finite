import FiniteBorsuk.HeightRaster

/-! Boundary errors for a periodic set of lattice points restricted to the annulus. -/
noncomputable section
open MeasureTheory Set PointCount Configuration
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

variable {m q : ℕ} {N T : ℝ} {P : Vector9 → Prop} {S : Finset Vector9}

theorem field_integrable (S : Finset Vector9) (m : ℕ) (N : ℝ) (q : ℕ) :
    Integrable (field S m N q) := by
  rw [field_sum]
  refine (integrable_finsetSum _ fun x _ => ?_).div_const _
  have : IsFiniteMeasure (volume.restrict (centerCube m N x)) :=
    isFiniteMeasure_restrict.mpr (cube_finite _ _)
  exact (integrable_indicator_iff (center_measurable _ _ _)).mpr (integrable_const 1)

theorem hits_full (hN : 0 < N) (z : Space)
    (sub : ∀ x, P x → z ∈ centerCube m N x → x ∈ S) :
    Prefix.count (anchor m N z) m P ≤ (hits S m N z).card := by
  let l := Prefix.select (Prefix.box (anchor m N z) m) P
  have nd : l.Nodup := Prefix.select_nodup (Prefix.box_nodup _ _) _
  have le : l.toFinset ⊆ hits S m N z := by
    intro x hx
    obtain ⟨mem,hp⟩ := Prefix.mem_select.mp (List.mem_toFinset.mp hx)
    have hz := (center_iff m hN z x).mpr mem
    exact Finset.mem_filter.mpr ⟨sub x hp hz,hz⟩
  exact (List.toFinset_card_of_nodup nd).symm.le.trans (Finset.card_le_card le)

theorem full_mass_lower (hN : 0 < N) (hq : 0 < q)
    (small : 2 * (m/N) ≤ 1/100) (period : ∀ a, Prefix.count a m P = q)
    (full : ∀ x, P x → position N x ∈ shell → x ∈ S) :
    V - 500*(2*(m/N)) ≤ (S.card:ℝ) * ((m:ℝ)/N)^9 / q := by
  let h := 2*((m:ℝ)/N)
  have bh : h ∈ Icc (0:ℝ) (1/100) := ⟨by unfold h; positivity,small⟩
  have ms := compact_shell.measurableSet
  have mb := (compact_boundary h).measurableSet
  have g : Integrable (shell.indicator (1 : Space → ℝ)) :=
    (integrable_indicator_iff ms).mpr (integrableOn_const compact_shell.measure_ne_top)
  have b : Integrable ((boundary h).indicator (1 : Space → ℝ)) :=
    (integrable_indicator_iff mb).mpr (integrableOn_const (compact_boundary h).measure_ne_top)
  have le : shell.indicator (1 : Space → ℝ) ≤
      field S m N q + (boundary h).indicator (1 : Space → ℝ) := by
    intro z
    have nn : 0 ≤ field S m N q z := by unfold field; positivity
    rw [Pi.add_apply]
    by_cases hz : z ∈ boundary h
    · rw [indicator_of_mem hz,Pi.one_apply]
      exact le_trans (indicator_le_self' (fun _ _ => zero_le_one) z) (le_add_of_nonneg_left nn)
    rw [indicator_of_notMem hz,add_zero]
    by_cases hs : z ∈ shell
    · rw [indicator_of_mem hs,Pi.one_apply,field,le_div_iff₀ (by positivity),one_mul]
      have hc : q ≤ (hits S m N z).card := by
        rw [← period (anchor m N z)]
        apply hits_full hN
        intro x hp hc
        apply full x hp
        have d := abs_le.mp ((abs_norm_sub_norm_le z (position N x)).trans
          (center_distance m hN hc))
        have l : 1/2 + h < ‖z‖ := by
          by_contra! hn
          exact hz (Or.inl (band_iff.mpr ⟨by linarith [hs.1,bh.1],hn⟩))
        have u : ‖z‖ < 1 - h := by
          by_contra! hn
          exact hz (Or.inr (band_iff.mpr ⟨hn,by linarith [hs.2,bh.1]⟩))
        dsimp [h] at l u
        have pos : 0 ≤ (m:ℝ)/N := by positivity
        constructor <;> linarith only [l,u,d.1,d.2,pos]
      exact Nat.cast_le.mpr hc
    rw [indicator_of_notMem hs]
    exact nn
  have t := integral_mono g ((field_integrable _ _ _ _).add b) le
  rw [integral_add' (field_integrable _ _ _ _) b,integral_indicator_one ms,
    integral_indicator_one mb,field_mass S m hN] at t
  exact sub_le_iff_le_add.mpr (t.trans (add_le_add le_rfl (boundary_volume bh)))

theorem band_mass_upper (hN : 0 < N) (period : ∀ a, Prefix.count a m P = q)
    (allowed : ∀ x ∈ S, P x) {D : Set Space} (hd : IsCompact D)
    (sub : ∀ x ∈ S, centerCube m N x ⊆ D) :
    (S.card:ℝ) * ((m:ℝ)/N)^9 / q ≤ volume.real D := by
  have hd' : Integrable (D.indicator (1 : Space → ℝ)) :=
    (integrable_indicator_iff hd.measurableSet).mpr (integrableOn_const hd.measure_ne_top)
  rw [← field_mass S m hN,← integral_indicator_one hd.measurableSet]
  apply integral_mono (field_integrable _ _ _ _) hd'
  intro z
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,Pi.one_apply,field]
    have h := hits_count (m := m) hN allowed z
    rw [period] at h
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  have eq : hits S m N z = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨mem,hc⟩ := Finset.mem_filter.mp hx
    exact hz (sub x mem hc)
  simp [field,eq,hz]

theorem full_mass_upper (hN : 0 < N) (small : 2*(m/N) ≤ 1/100)
    (period : ∀ a, Prefix.count a m P = q)
    (allowed : ∀ x ∈ S, P x) (ann : ∀ x ∈ S, position N x ∈ shell) :
    (S.card:ℝ) * ((m:ℝ)/N)^9 / q ≤ V + 500*(2*(m/N)) := by
  apply le_trans _ (expanded_volume ⟨by positivity,small⟩)
  apply band_mass_upper hN period allowed (compact_shell.union (compact_boundary _))
  intro x hx z hz
  have d := abs_le.mp ((abs_norm_sub_norm_le z (position N x)).trans (center_distance m hN hz))
  have nn : 0 ≤ (m:ℝ)/N := by positivity
  have h := ann x hx
  by_cases lo : ‖z‖ < 1/2
  · exact Or.inr (Or.inl (band_iff.mpr (by constructor <;> linarith only [lo,h.1,d.1,nn])))
  by_cases hi : 1 < ‖z‖
  · exact Or.inr (Or.inr (band_iff.mpr (by constructor <;> linarith only [hi,h.2,d.2,nn])))
  exact Or.inl ⟨le_of_not_gt lo,le_of_not_gt hi⟩

theorem trim_loss (hN : 0 < N) (hT : 1 ≤ T)
    (small : 2*(m/N)*T + 2*(m/N) ≤ 1/100)
    (period : ∀ a, Prefix.count a m P = q)
    (allowed : ∀ x ∈ S, P x) (ann : ∀ x ∈ S, position N x ∈ shell) :
    ((S.card:ℝ) - (S.filter (trimmed m N T)).card) * ((m:ℝ)/N)^9 / q ≤
      500*(2*(m/N)*T + 2*(m/N)) := by
  let D := S.filter (fun x => ¬ trimmed m N T x)
  have eq : (S.card:ℝ) - (S.filter (trimmed m N T)).card = D.card := by
    rw [sub_eq_iff_eq_add,← Nat.cast_add,add_comm]
    exact congrArg Nat.cast (Finset.card_filter_add_card_filter_not (trimmed m N T)).symm
  rw [eq]
  have hT' : 0 ≤ T := zero_le_one.trans hT
  apply le_trans _ (boundary_volume ⟨by positivity,small⟩)
  apply band_mass_upper hN period (fun x hx => allowed x (Finset.mem_filter.mp hx).1)
    (compact_boundary _)
  intro x hx z hz
  obtain ⟨mem,ntrim⟩ := Finset.mem_filter.mp hx
  have d := abs_le.mp ((abs_norm_sub_norm_le z (position N x)).trans (center_distance m hN hz))
  have nn : 0 ≤ (m:ℝ)/N := by positivity
  have nn' := mul_nonneg nn hT'
  have h := ann x mem
  by_cases lo : ‖position N x‖ < 1/2 + 2*((m:ℝ)/N)*T
  · exact Or.inl (band_iff.mpr (by constructor <;> linarith only [lo,h.1,d.1,d.2,nn,nn']))
  have hi := lt_of_not_ge (fun le => ntrim ⟨le_of_not_gt lo,le⟩)
  exact Or.inr (band_iff.mpr (by constructor <;> linarith only [hi,h.2,d.1,d.2,nn,nn']))

end FiniteBorsuk.Height
