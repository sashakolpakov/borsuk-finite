import FiniteBorsuk.HeightArcDecay
import FiniteBorsuk.HeightArcGroup

/-!
The finite sets of remaining orders in §7.3 need no enumeration.
Charge each selected denominator to a disjoint real interval ending
at that denominator. For odd e those intervals have length two,
and for multiples of a fixed prime power they have that power as length.
-/
noncomputable section
open Set Filter MeasureTheory
namespace FiniteBorsuk.HeightArc

private theorem spaced {E : Finset ℕ} {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (lo : ∀ e ∈ E, a+m ≤ e)
    (gap : ∀ e ∈ E, ∀ d ∈ E, e < d → e+m ≤ d)
    {k : ℕ} (hk : 2 < k) :
    (m:ℝ) * (∑ e ∈ E, 1 / Real.sqrt ((e:ℝ)^k)) ≤
      -(a:ℝ)^(-(k:ℝ)/2+1) / (-(k:ℝ)/2+1) := by
  let b : ℝ := -(k:ℝ)/2
  have hb : b < -1 := by
    have : (2:ℝ) < k := by exact_mod_cast hk
    unfold b; linarith
  have h₀ : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have h₁ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let I := fun e : ℕ => Ioc ((e:ℝ)-m) (e:ℝ)
  have sub (e) (he : e ∈ E) : I e ⊆ Ioi (a:ℝ) := by
    have l : (a:ℝ) + m ≤ e := by exact_mod_cast lo e he
    exact fun _ hx => (le_sub_iff_add_le.mpr l).trans_lt hx.1
  have dis : (E:Set ℕ).Pairwise (fun e d => Disjoint (I e) (I d)) := by
    intro e he d hd h
    rcases lt_or_gt_of_ne h with ed | de
    · exact Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr (by exact_mod_cast gap e he d hd ed))
    · exact (Ioc_disjoint_Ioc_of_le
        (le_sub_iff_add_le.mpr (show (d:ℝ)+m ≤ e by exact_mod_cast gap d hd e he de))).symm
  have hi := integrableOn_Ioi_rpow_of_lt hb h₀
  have hall : (⋃ e ∈ E, I e) ⊆ Ioi (a:ℝ) :=
    Set.iUnion₂_subset fun e he => sub e he
  have hu := setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono
    (fun x hx => Real.rpow_nonneg (h₀.trans hx).le b)) (Eventually.of_forall hall)
  rw [integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) dis
    (fun e he => hi.mono_set (sub e he)),integral_Ioi_rpow_of_lt hb h₀] at hu
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro e he
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr (by have := lo e he; omega)
  have hh : IntegrableOn (fun _ => (e:ℝ)^b) (I e) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h := integral_mono_ae hh (hi.mono_set (sub e he))
    ((ae_restrict_mem (show MeasurableSet (I e) from measurableSet_Ioc)).mono
      (fun x hx => Real.rpow_le_rpow_of_nonpos (h₀.trans (sub e he hx)) hx.2
        (show b ≤ 0 by linarith)))
  unfold I at h
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc, sub_sub_cancel,max_eq_left h₁.le] at h
  rw [← negative_half he']
  exact h

theorem odd_tail (E : Finset ℕ) (h : ∀ e ∈ E, 3000 < e ∧ Odd e) :
    (∑ e ∈ E, 1 / Real.sqrt ((e:ℝ)^7)) ≤ 1 / (5 * Real.sqrt (2999^5)) := by
  have h' := spaced (E:=E) (a:=2999) (m:=2) (by decide) (by decide)
    (fun e he => (h e he).1)
    (fun e he d hd lt => by
      obtain ⟨i,rfl⟩ := (h e he).2
      obtain ⟨j,rfl⟩ := (h d hd).2
      omega) (k:=7) (by decide)
  have e : -(7:ℝ)/2+1 = -(5:ℝ)/2 := by norm_num
  have u := negative_half (by norm_num : (0:ℝ) < 2999) 5
  push_cast at h' u
  rw [e,u] at h'
  refine le_of_mul_le_mul_left (h'.trans_eq ?_) (by norm_num)
  ring

private theorem spaced_five (E : Finset ℕ) {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (lo : ∀ e ∈ E, a+m ≤ e)
    (gap : ∀ e ∈ E, ∀ d ∈ E, e < d → e+m ≤ d) :
    (m:ℝ) * (∑ d ∈ E, 1 / Real.sqrt ((d:ℝ)^5)) ≤ 2 / (3 * Real.sqrt ((a:ℝ)^3)) := by
  have h := spaced ha hm lo gap (k:=5) (by decide)
  have e : -(5:ℝ)/2+1 = -(3:ℝ)/2 := by norm_num
  have u := negative_half (Nat.cast_pos.mpr ha : 0 < (a:ℝ)) 3
  push_cast at h u
  rw [e,u] at h
  exact h.trans_eq (by ring)

theorem order_tail (E : Finset ℕ) {M : ℕ} (hM : 0 < M) (h : ∀ d ∈ E, M < d) :
    (∑ d ∈ E, 1 / Real.sqrt ((d:ℝ)^5)) ≤ 2 / (3 * Real.sqrt ((M:ℝ)^3)) := by
  simpa only [Nat.cast_one,one_mul] using
    spaced_five E hM (m:=1) (by decide) h (fun _ _ _ _ e => e)


private theorem next_multiple {m x y : ℕ} (hx : m ∣ x) (hy : m ∣ y) (h : x < y) :
    x+m ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
  omega

theorem multiple_tail (E : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (h : ∀ d ∈ E, 0 < d ∧ m ∣ d) :
    (∑ d ∈ E, 1 / Real.sqrt ((d:ℝ)^5)) ≤ 2 / Real.sqrt ((m:ℝ)^5) := by
  have ha : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have lo (d) (hd : d ∈ E.erase m) : m+m ≤ d := by
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp hd
    have t := h d he
    exact next_multiple (dvd_refl _) t.2 (lt_of_le_of_ne (Nat.le_of_dvd t.1 t.2) hne.symm)
  have gap (d) (hd : d ∈ E.erase m) (e) (he : e ∈ E.erase m) (lt : d < e) : d+m ≤ e :=
    next_multiple (h d (Finset.mem_of_mem_erase hd)).2
      (h e (Finset.mem_of_mem_erase he)).2 lt
  have tail := spaced_five _ hm hm lo gap
  let f (d : ℕ) := 1 / Real.sqrt ((d:ℝ)^5)
  have step : (∑ d ∈ E.erase m, f d) ≤ f m := by
    have eq : Real.sqrt ((m:ℝ)^5) = m * Real.sqrt ((m:ℝ)^3) := by
      rw [show (m:ℝ)^5 = (m:ℝ)^2 * (m:ℝ)^3 by ring,Real.sqrt_mul (by positivity),
        Real.sqrt_sq ha.le]
    refine le_of_mul_le_mul_left (tail.trans ?_) ha
    unfold f
    rw [eq]
    field_simp
    norm_num
  have le : (∑ d ∈ E, f d) ≤ ∑ d ∈ insert m E, f d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      (fun _ _ _ => by unfold f; positivity)
  rw [← Finset.insert_erase_eq_insert,Finset.sum_insert (Finset.notMem_erase _ _)] at le
  refine le.trans ((add_le_add le_rfl step).trans_eq ?_)
  unfold f
  ring

theorem extra_tail {ι : Type*} (E : Finset ℕ) (P : Finset ι) (q : ι → ℕ)
    (hp : P.card ≤ 430) (hq : ∀ i ∈ P, 10^11 < q i)
    (h : ∀ d ∈ E, 0 < d ∧ ∃ i ∈ P, q i ∣ d) :
    (∑ d ∈ E, 1 / Real.sqrt ((d:ℝ)^5)) ≤ (2*430) / Real.sqrt (10^55) := by
  classical
  let f (d : ℕ) := 1 / Real.sqrt ((d:ℝ)^5)
  have hf (d) : 0 ≤ f d := by unfold f; positivity
  calc
    _ ≤ ∑ d ∈ E, ∑ i ∈ P, if q i ∣ d then f d else 0 := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨j,hj,hjd⟩ := (h d hd).2
      have z (i : ι) (_ : i ∈ P) : 0 ≤ (if q i ∣ d then f d else 0) := by
        split
        · exact hf d
        · exact le_rfl
      have v := Finset.single_le_sum z hj
      rw [ite_eq_left hjd] at v
      exact v
    _ ≤ ∑ _ ∈ P, 2 / Real.sqrt (10^55) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter]
      refine (multiple_tail _ (Nat.zero_lt_of_lt (hq i hi)) (fun d hd =>
        ⟨(h d (Finset.mem_filter.mp hd).1).1,(Finset.mem_filter.mp hd).2⟩)).trans ?_
      have he : (10:ℝ)^11 ≤ q i := by exact_mod_cast (hq i hi).le
      gcongr
      rw [show (10:ℝ)^55 = ((10:ℝ)^11)^5 by rw [← pow_mul]]
      gcongr
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (P.card:ℝ)]
      have he : (P.card:ℝ) ≤ 430 := by exact_mod_cast hp
      gcongr

end FiniteBorsuk.HeightArc
