import PointCount.PrefixArcDual
import FiniteBorsuk.HeightArcOutside
import FiniteBorsuk.HeightArcTools

/-!
The fixed-noise arithmetic transform in Section 7.3. Over every
modulus L carrying the chart, both parameter boxes have side m=L/R.
The squared operator estimate for counting measure has right side
m¹⁴/d'⁷. The proof works in arbitrary translated boxes and does not
choose an orthonormal basis modulo any prime.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount PointCount.Prefix Configuration
open scoped Classical ComplexConjugate

variable {L m R : ℕ} {u v : Vector9} {w g : ℤ}

def params (o : Param) (m : ℕ) : Finset Param := (box o m).toFinset

theorem mem_params {o b : Param} : b ∈ params o m ↔ Inside o m b := by
  rw [params,List.mem_toFinset,mem_box]

theorem params_card (o : Param) (m : ℕ) : (params o m).card = m^7 := by
  rw [params,List.toFinset_card_of_nodup (box_nodup _ _),box_length]

theorem class_card {d : ℕ} (hd : 0 < d) (hm : 0 < m) (dvd : d ∣ m) (o a : Param) :
    ((params o m).filter fun b => Cong d b a).card = (m/d)^7 := by
  have eq : ((params o m).filter fun b => Cong d b a) =
      (select (box o m) (fun b => Cong d b a)).toFinset := by
    ext
    simp only [params,Finset.mem_filter,List.mem_toFinset,mem_select]
  rw [eq,List.toFinset_card_of_nodup (select_nodup (box_nodup _ _) _)]
  exact count_class_dvd hd hm dvd o a

theorem translate_params (hm : 0 < m) (o z : Param) (f : Param → ℂ) :
    (∑ x ∈ params o m, f (wrap o m (plus x 1 z))) = ∑ x ∈ params o m, f x := by
  apply Finset.sum_bij (fun x _ => wrap o m (plus x 1 z))
  · intro x _
    exact mem_params.mpr (wrap_inside hm _ _)
  · intro x hx y hy eq
    apply (mem_params.mp hx).eq (mem_params.mp hy)
    intro i
    simpa only [plus,add_sub_add_right_eq_sub] using ((wrap_eq hm o _ _).mp eq) i
  · intro x hx
    refine ⟨wrap o m (diff x z),mem_params.mpr (wrap_inside hm _ _),?_⟩
    apply (wrap_inside hm _ _).eq (mem_params.mp hx)
    apply (wrap_cong _ _ _).symm.trans
    intro i
    have eq := (wrap_cong o m (diff x z)).symm i
    rw [show plus (wrap o m (diff x z)) 1 z i - x i =
      wrap o m (diff x z) i - diff x z i by simp only [plus,diff]; ring]
    exact eq
  · intro _ _
    rfl

private theorem ang_one (r : Center) (x : ℤ) :
    angle r ^ x = 1 ↔ (r.val.den : ℤ) ∣ x := by
  rcases Int.eq_nat_or_neg x with ⟨n,rfl|rfl⟩
  · rw [zpow_natCast,← orderOf_dvd_iff_pow_eq_one, angle_order, Int.natCast_dvd_natCast]
  · rw [zpow_neg,inv_eq_one,zpow_natCast,← orderOf_dvd_iff_pow_eq_one,angle_order,
      dvd_neg,Int.natCast_dvd_natCast]

theorem ang_eq (r : Center) {a b : ℤ} (h : (r.val.den : ℤ) ∣ a - b) :
    angle r ^ a = angle r ^ b := by
  rw [← ang_one r, zpow_sub₀ (angle_ne_zero _), div_eq_one_iff_eq
    (zpow_ne_zero _ (angle_ne_zero _))] at h
  exact h

def reduced (r : Center) (R : ℕ) := r.val.den / r.val.den.gcd (4*R^2)

theorem reduced_pos (r : Center) (R : ℕ) : 0 < reduced r R :=
  Nat.div_pos (Nat.gcd_le_left _ r.val.den_pos) (Nat.gcd_pos_of_pos_left _ r.val.den_pos)

theorem reduced_dvd (r : Center) (R : ℕ) (x : ℤ) :
    (reduced r R : ℤ) ∣ x ↔ (r.val.den : ℤ) ∣ 4*(R:ℤ)^2*x := by
  rw [← Int.natAbs_dvd_natAbs,← Int.natAbs_dvd_natAbs (a := (r.val.den:ℤ))]
  simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (4:ℤ).natAbs = 4 from rfl]
  let q := r.val.den
  let a := 4*R^2
  change q / q.gcd a ∣ x.natAbs ↔ q ∣ a*x.natAbs
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  constructor
  · intro h
    have v := Nat.mul_dvd_mul (dvd_refl (q.gcd a)) h
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at v
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left a r.val.den_pos)
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

def shiftedWave (r : Center) (u v : Vector9) (w g : ℤ) (R : ℕ) (o : Param)
    (n p : Vector9) (x b : Param) :=
  Sampling.wave (dot (shift u v w g R o n x) (shift u v w g R o p b)) (r.val : ℝ)

private theorem cross_phase (r : Center) (x y : ℤ) :
    Sampling.wave x (r.val:ℝ) * conj (Sampling.wave y (r.val:ℝ)) =
      angle r ^ (x-y) := by
  apply mul_left_cancel₀ (zpow_ne_zero y (angle_ne_zero r))
  rw [← zpow_add₀ (angle_ne_zero r),show y + (x-y) = x by ring, ← center_wave,← center_wave]
  rw [mul_left_comm,Complex.mul_conj,← Complex.sq_norm,wave_norm]
  simp

private theorem correlation_zero (r : Center) (h : Split L u v) (k : Basis L u v w g)
    (hl : r.val.den ∣ L) (hr : R*m = L) (hL : 0 < L) (hm : 0 < m) (o s : Param) (n p : Vector9)
    (b c : Param) (bad : ¬ Cong (reduced r R) b c) :
    ∑ x ∈ params s m, shiftedWave r u v w g R o n p x b *
      conj (shiftedWave r u v w g R o n p x c) = 0 := by
  let l := lift u v w g
  let X := shift u v w g R o n
  let Y := shift u v w g R o p
  let D := fun x => dot (X x) (Y b) - dot (X x) (Y c)
  let F := fun x => angle r ^ D x
  have hd : reduced r R ∣ m := by
    have hR : R ∣ L := ⟨m,hr.symm⟩
    have pos : 0 < R := Nat.pos_of_dvd_of_pos hR hL
    simpa only [reduced,← hr, Nat.mul_div_cancel_left _ pos] using
      (LocalCount.kernel_order r.val.den_pos hR hl).2.1
  have hd' : (reduced r R : ℤ) ∣ (L : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hd.trans (hr ▸ dvd_mul_left _ R))
  simp only [shiftedWave,cross_phase]
  change (∑ x ∈ params s m, F x) = 0
  by_contra ne
  apply bad
  apply (h.down hd').perfect (k.down hd')
  intro z
  let A := dot (l z) (l b) - dot (l z) (l c)
  let t : ℤ := 4 * (R:ℤ)^2
  let T := fun x => wrap s m (plus x 1 z)
  have step (x : Param) : F (T x) = angle r ^ (t*A) * F x := by
    have eq : (reduced r R : ℤ) ∣
        dot (diff (l (T x)) (l x)) (diff (l b) (l c)) - A := by
      have hh : Cong (reduced r R) (T x) (plus x 1 z) :=
        (wrap_cong s m (plus x 1 z)).symm.down (Int.natCast_dvd_natCast.mpr hd)
      have a := ((k.down hd').same.mpr hh).left (diff (l b) (l c))
      rw [lift_plus,dot_plus] at a
      simp only [A,l,diff,dot_plus,dot_plus'] at a ⊢
      convert a using 1
      ring
    have e := (reduced_dvd r R _).mp eq
    have r1 := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hl)
      (mixed_dot h k R o n p (T x) x b c)
    have g1 := Int.dvd_add r1 e
    unfold F
    rw [← zpow_add₀ (angle_ne_zero r)]
    apply ang_eq
    simp only [D,X,Y,diff,dot_plus,dot_plus',t,l] at g1 ⊢
    convert g1 using 1
    ring
  have trans := translate_params hm s z F
  change (∑ x ∈ params s m, F (T x)) = _ at trans
  simp_rw [step] at trans
  rw [← Finset.mul_sum] at trans
  have he : angle r ^ (t*A) = 1 := mul_right_cancel₀ ne (trans.trans (one_mul _).symm)
  exact (reduced_dvd r R _).mpr ((ang_one _ _).mp he)


private theorem class_sum {d : ℕ} (hd : 0 < d) (hm : 0 < m) (dvd : d ∣ m)
    (t : Param) (f : Param → ℝ) :
    (∑ b ∈ params t m, ∑ c ∈ params t m, if Cong d b c then f b + f c else 0) =
      2 * ((m/d:ℕ):ℝ)^7 * ∑ b ∈ params t m, f b := by
  let s := params t m
  let U := fun b c : Param => if Cong d c b then f b else 0
  have cnt (b : Param) : (∑ c ∈ s, U b c) = ((m/d:ℕ):ℝ)^7 * f b := by
    unfold U s
    rw [← Finset.sum_filter, Finset.sum_const, class_card hd hm dvd, nsmul_eq_mul,
      Nat.cast_pow]
  have eq (b c : Param) : (if Cong d b c then f b + f c else 0) = U b c + U c b := by
    have iff : Cong d c b ↔ Cong d b c := ⟨Cong.symm,Cong.symm⟩
    by_cases h : Cong d b c <;> simp only [U,iff,h,↓reduceIte,add_zero]
  have sw : (∑ b ∈ s, ∑ c ∈ s, U c b) = ∑ b ∈ s, ∑ c ∈ s, U b c :=
    Finset.sum_comm
  simp only [eq,Finset.sum_add_distrib]
  change (∑ b ∈ s, ∑ c ∈ s, U b c) + (∑ b ∈ s, ∑ c ∈ s, U c b) = _
  rw [sw]
  simp_rw [cnt]
  rw [← Finset.mul_sum]
  change _ = 2 * ((m/d:ℕ):ℝ)^7 * ∑ b ∈ s, f b
  ring

private theorem matrix_bound {d : ℕ} (hd : 0 < d) (hm : 0 < m) (dvd : d ∣ m)
    (s t : Param) (K : Param → Param → ℂ)
    (unit : ∀ x b, ‖K x b‖ = 1)
    (zero : ∀ b c, ¬ Cong d b c → (∑ x ∈ params s m, K x b * conj (K x c)) = 0)
    (f : Param → ℂ) :
    (d:ℝ)^7 * (∑ x ∈ params s m, ‖∑ b ∈ params t m, f b * K x b‖^2)
      ≤ (m:ℝ)^14 * ∑ b ∈ params t m, ‖f b‖^2 := by
  let G := fun b c => ∑ x ∈ params s m, K x b * conj (K x c)
  let F := fun x => ∑ b ∈ params t m, f b * K x b
  let P := fun b c => f b * conj (f c) * G b c
  have gram : ((∑ x ∈ params s m, ‖F x‖^2:ℝ):ℂ) =
      ∑ b ∈ params t m, ∑ c ∈ params t m, P b c := by
    simp only [F,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show P b c = f b * conj (f c) * G b c from rfl]
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul]
    ring
  have bound (b c : Param) : ‖G b c‖ ≤ (m:ℝ)^7 := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,Complex.norm_conj,unit,mul_one,Finset.sum_const,nsmul_eq_mul,
      params_card, Nat.cast_pow,le_refl]
  have entry (b c : Param) :
      ‖P b c‖ ≤ (m:ℝ)^7 / 2 * if Cong d b c then ‖f b‖^2 + ‖f c‖^2 else 0 := by
    split
    · unfold P
      rw [norm_mul,norm_mul,Complex.norm_conj]
      refine (mul_le_mul_of_nonneg_left (bound b c) (by positivity)).trans ?_
      have sq := sq_nonneg (‖f b‖ - ‖f c‖)
      nlinarith only [mul_nonneg (show 0 ≤ (m:ℝ)^7 by positivity) sq]
    · rename_i ne
      have g0 : G b c = 0 := zero b c ne
      simp [P,g0]
  have tot : (∑ x ∈ params s m, ‖F x‖^2) ≤
      (m:ℝ)^7 / 2 * (2 * ((m/d:ℕ):ℝ)^7 * ∑ b ∈ params t m, ‖f b‖^2) := by
    rw [← Real.norm_of_nonneg (show 0 ≤ ∑ x ∈ params s m, ‖F x‖^2 by positivity),
      ← Complex.norm_real, gram, ← class_sum hd hm dvd t (fun b => ‖f b‖^2), Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => entry b c)
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans ?_
  have eq : (d:ℝ)^7 * ((m/d:ℕ):ℝ)^7 = (m:ℝ)^7 := by
    rw [← mul_pow,← Nat.cast_mul,Nat.mul_div_cancel' dvd]
  apply le_of_eq
  linear_combination (m:ℝ)^7 * (∑ b ∈ params t m, ‖f b‖^2) * eq

/-- Cleared squared norm of the complete local operator with fixed
noise on the two sides, in counting measure. Dividing both sides by
m¹⁴ is exactly the two independent uniform averages in the kernel. -/
theorem seven_l2 (r : Center) (h : Split L u v) (k : Basis L u v w g)
    (hl : r.val.den ∣ L) (hr : R ∣ L) (o s t : Param) (n p : Vector9) (f : Param → ℂ)
    (hL : 0 < L) :
    (reduced r R:ℝ)^7 * (∑ x ∈ params s (L/R), ‖∑ b ∈ params t (L/R),
      f b * shiftedWave r u v w g R o n p x b‖^2) ≤
    ((L/R:ℕ):ℝ)^14 * ∑ b ∈ params t (L/R), ‖f b‖^2 := by
  have hm := Nat.div_pos (Nat.le_of_dvd hL hr) (Nat.pos_of_dvd_of_pos hr hL)
  apply matrix_bound (reduced_pos r R) hm (LocalCount.kernel_order r.val.den_pos hr hl).2.1
  · intro x b
    exact wave_norm _ _
  · exact correlation_zero r h k hl (Nat.mul_div_cancel' hr) hL hm o s n p

end FiniteBorsuk.HeightArc
