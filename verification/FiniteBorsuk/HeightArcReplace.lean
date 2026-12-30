import FiniteBorsuk.HeightArcOmitted

/-!
Integrating and summing the centered-cube replacement errors and
the real tails. The denominators appear with their actual reduced
multiplicities. No equidistribution of numerators is used.
-/
noncomputable section
open MeasureTheory Set Filter
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc
open scoped Classical

variable {s N M : ℝ} {T : ℕ}

def replacementCost (s N M : ℝ) (T : ℕ) := 6000*s^12 * M^2 * T^4 / N^2

def extensionCost (s R : ℝ) (T : ℕ) :=
  6400 * s^17 * R^7 / ((T:ℝ) * Real.sqrt T)

def completeSum (T : ℕ) (F : Center → ℝ → ℂ) :=
  ∑ r ∈ upTo T, ∫ t, F r t

theorem sum_uniform {E : Type*} [SeminormedAddCommGroup E] (F : Center → E)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r ∈ upTo T, ‖F r‖ ≤ C / (r.val.den:ℝ)) :
    ‖∑ r ∈ upTo T, F r‖ ≤ T * C := by
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ n : ℕ, n ≤ T → (∑ r ∈ upTo n, ‖F r‖) ≤ n * C from this T le_rfl
  intro n hn
  induction n with
  | zero => simp [upTo_zero]
  | succ n ih =>
    rw [sum_succ,Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (Nat.le_of_succ_le hn)) ?_
    refine (shell_bound F (n+1) (b:=C/((n+1:ℕ):ℝ)) (by positivity) ?_).trans_eq ?_
    · intro r hr
      simpa only [hr] using hf r ((mem_upTo _ _).mpr (hr.symm ▸ hn))
    · field_simp

private theorem quadratic_integral {W : ℝ} (hw : 0 ≤ W) (C : ℝ) :
    (∫ t in Icc (-W) W, C*t^2) = C*(2/3)*W^3 := by
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -W ≤ W),integral_pow]
  norm_num
  ring

theorem per_grid (hs : 0 < s) (hn : 0 < N) (T : ℕ) (r : Center)
    {f g : ℝ → ℂ} (hf : IntegrableOn f (band T s r)) (hg : IntegrableOn g (band T s r))
    (e : ∀ t ∈ band T s r, ‖f t-g t‖ ≤ 8000*s^18*(M*r.val.den*t/N)^2) :
    ‖(∫ t in band T s r, f t) - (∫ t in band T s r, g t)‖ ≤
      (6000*s^12*M^2*T^3/N^2)/(r.val.den:ℝ) := by
  let C := 8000*s^18*(M*r.val.den/N)^2
  have hq : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
  have hw : 0 ≤ width T s r.val.den := by unfold width; positivity
  have h : ∀ t ∈ band T s r, ‖f t-g t‖ ≤ C*t^2 := fun t ht =>
    (e t ht).trans_eq (by unfold C; ring)
  have hi : IntegrableOn (fun t => C*t^2) (band T s r) :=
    (show Continuous (fun t : ℝ => C*t^2) by fun_prop).integrableOn_Icc
  rw [← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) hi
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => h t ht)).trans ?_)
  rw [band,quadratic_integral hw C]
  calc
    _ = ((8000*(2/3))*s^12*M^2*T^3/N^2)/(r.val.den:ℝ) := by
      unfold C width
      field_simp
    _ ≤ _ := by gcongr; norm_num

theorem replace_window (hs : 0 < s) (hn : 0 < N)
    {F G : Center → ℝ → ℂ}
    (hf : ∀ r ∈ upTo T, IntegrableOn (F r) (band T s r))
    (hg : ∀ r ∈ upTo T, IntegrableOn (G r) (band T s r))
    (e : ∀ r ∈ upTo T, ∀ t ∈ band T s r,
      ‖F r t - G r t‖ ≤ 8000*s^18*(M*r.val.den*t/N)^2) :
    ‖windowSum T s F - windowSum T s G‖ ≤ replacementCost s N M T := by
  rw [windowSum,windowSum,← Finset.sum_sub_distrib]
  exact (sum_uniform _ (C:=6000*s^12*M^2*T^3/N^2) (by positivity)
    (fun r hr => per_grid hs hn T r (hf r hr) (hg r hr) (e r hr))).trans_eq
      (by unfold replacementCost; ring)

theorem extend_window {R : ℝ} (hs : 0 < s) (hR : 0 < R) (hT : 0 < T)
    {F : Center → ℝ → ℂ} (hi : ∀ r ∈ upTo T, Integrable (F r))
    (e : ∀ r ∈ upTo T,
      (∫ t in {t : ℝ | width T s r.val.den < |t|}, ‖F r t‖) ≤
        6400*s^17*R^7/((T:ℝ)^3 * Real.sqrt T)) :
    ‖windowSum T s F - completeSum T F‖ ≤ extensionCost s R T := by
  rw [norm_sub_rev,completeSum,windowSum,← Finset.sum_sub_distrib]
  let C := 6400*s^17*R^7/((T:ℝ)^3 * Real.sqrt T)
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  refine (sum_uniform _ (C:=T*C) (by positivity) ?_).trans_eq ?_
  · intro r hr
    have hq : 0 < (r.val.den:ℝ) := Nat.cast_pos.mpr r.val.den_pos
    have hq' : (r.val.den:ℝ) ≤ T := Nat.cast_le.mpr ((mem_upTo _ _).mp hr)
    have he : {t : ℝ | width T s r.val.den < |t|} = Set.univ \ band T s r := by
      ext t
      simp only [band, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, true_and, mem_Icc,
        ← abs_le, not_le]
    have hu := (e r hr).trans ((le_div_iff₀ hq).mpr
      (show C*r.val.den ≤ T*C by rw [mul_comm]; gcongr))
    rw [he] at hu
    have hi' := (hi r hr).integrableOn (s:=Set.univ)
    rw [← setIntegral_univ (f:=F r),
      ← setIntegral_sdiff (show MeasurableSet (band T s r) from measurableSet_Icc) hi' (Set.subset_univ (band T s r))]
    exact (norm_integral_le_integral_norm _).trans hu
  · unfold C extensionCost
    field_simp

end FiniteBorsuk.HeightArc
