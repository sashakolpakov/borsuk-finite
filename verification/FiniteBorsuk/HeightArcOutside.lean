import FiniteBorsuk.HeightArcGroup

/-!
The extra residue kernel of Section 7.3 acts on all nine coordinates.
For each center of exact order e the one-coordinate transform has
squared operator norm e for counting measure, by orthogonality. Taking
nine tensor factors and then the entire group costs at most e¹¹ in
the squared bound. Dividing by e¹⁸ gives the required e⁻⁷.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc Configuration
open scoped Classical ComplexConjugate
variable {e : ℕ} [NeZero e]

private def scalar (a x y : ZMod e) := ZMod.stdAddChar (x * (a * y))

private theorem exact_cancel {a : ZMod e} (h : (embed e a).val.den = e) (y : ZMod e) :
    a*y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    have d : orderOf (angle (embed e a)) ∣ y.val := by
      rw [orderOf_dvd_iff_pow_eq_one,embed_angle,← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm,h0,AddChar.map_zero_eq_one]
    rw [angle_order,h] at d
    exact (ZMod.natCast_zmod_val y).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr d)
  · rintro rfl
    simp

private theorem parseval {a : ZMod e} (h : (embed e a).val.den = e) (u : ZMod e → ℂ) :
    (∑ x, ‖∑ y, u y * scalar a x y‖ ^ 2) =
      (e : ℝ) * ∑ y, ‖u y‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  have term (z x : ZMod e) :
      u y * scalar a x y * conj (u z * scalar a x z) =
      (u y * conj (u z)) * ZMod.stdAddChar (x * (a*(y-z))) := by
    rw [map_mul, mul_sub, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
    unfold scalar
    ring
  simp_rw [term, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),
    exact_cancel h,sub_eq_zero,ZMod.card]
  simp [mul_comm]

abbrev Extra (e : ℕ) := Fin 9 → ZMod e

def residue {e : ℕ} (x : Vector9) : Extra e := fun i => (x i : ZMod e)

def extraWave (a : ZMod e) (x y : Extra e) : ℂ :=
  ∏ i, scalar a (x i) (y i)

private theorem evalSum (f : Fin 9 → ZMod e) (S : Finset (Fin 9)) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h,
      AddChar.map_add_eq_mul,ih]

theorem extraWave_eq (a : ZMod e) (x y : Vector9) :
    extraWave a (residue x) (residue y) =
      Sampling.wave (dot x y) ((embed e a).val : ℝ) := by
  rw [embed_wave,dot_sum,Int.cast_sum,Finset.mul_sum,evalSum]
  unfold extraWave
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [scalar,residue,residue,Int.cast_mul]
  congr 1
  ring

theorem character_l2 {a : ZMod e} (h : (embed e a).val.den = e)
    (u : Extra e → ℂ) :
    (∑ x, ‖∑ y, u y * extraWave a x y‖ ^ 2) ≤
      (e : ℝ)^9 * ∑ y, ‖u y‖ ^ 2 := by
  have h1 (v : ZMod e → ℂ) : 1 * (∑ x, ‖∑ y, v y * scalar a x y‖ ^ 2) ≤
      (e : ℝ) * ∑ y, ‖v y‖ ^ 2 := by rw [one_mul,parseval h]
  simpa only [one_pow,one_mul,extraWave] using
    Sampling.tensor zero_le_one (Nat.cast_nonneg e) (scalar a) h1 9 u

def primitiveSet (e : ℕ) [NeZero e] :=
  Finset.univ.filter fun a : ZMod e => (embed e a).val.den = e

def extraKernel (x y : Extra e) : ℂ :=
  ∑ a ∈ primitiveSet e, extraWave a x y

theorem extraKernel_eq (e : ℕ) [NeZero e] (x y : Vector9) :
    extraKernel (e := e) (residue x) (residue y) =
      ∑ r ∈ exactOrder e, Sampling.wave (dot x y) (r.val : ℝ) := by
  rw [exactOrder,centers_eq, Finset.filter_map,Finset.sum_map,extraKernel,primitiveSet]
  exact Finset.sum_congr rfl fun a _ => extraWave_eq a x y

private theorem sq_sum_norm {α : Type} (S : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ S, f a‖^2 ≤ S.card * ∑ a ∈ S, ‖f a‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun a => ‖f a‖)

/-- Effective bound for the entire outside group before normalization. -/
theorem outside_l2 (u : Extra e → ℂ) :
    (∑ x, ‖∑ y, u y * extraKernel x y‖ ^ 2) ≤
      (e : ℝ)^11 * ∑ y, ‖u y‖ ^ 2 := by
  let S := primitiveSet e
  let g := fun a x => ∑ y, u y * extraWave a x y
  have eq (x : Extra e) : (∑ y, u y * extraKernel x y) = ∑ a ∈ S, g a x := by
    simp only [extraKernel,Finset.mul_sum]
    exact Finset.sum_comm
  have he : (S.card : ℝ) ≤ e := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card e)
  have hl (a : ZMod e) (ha : a ∈ S) :
      (∑ x, ‖g a x‖^2) ≤ (e:ℝ)^9 * ∑ y, ‖u y‖^2 :=
    character_l2 (Finset.mem_filter.mp ha).2 _
  simp_rw [eq]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => sq_sum_norm S (fun a => g a x))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (e:ℝ) * ((e:ℝ) * ((e:ℝ)^9 * ∑ y, ‖u y‖^2)) := by gcongr
    _ = _ := by ring


/-- Fixing the old residue, all e⁹ new residue vectors occur, each
exactly once. The additional coordinate is a multiple of M. -/
def noisy (M : ℕ) (x : Vector9) (h : Extra e) : Vector9 :=
  PointCount.Prefix.plus x M (fun i => ((h i).val : ℤ))

theorem noisy_cong (M : ℕ) (x : Vector9) (h : Extra e) :
    PointCount.Prefix.Cong M (noisy M x h) x := by
  intro i
  exact ⟨((h i).val : ℤ), by simp [noisy,PointCount.Prefix.plus]⟩

def noisePerm {M : ℕ} (hM : e.Coprime M) (x : Vector9) : Extra e ≃ Extra e :=
  Equiv.ofBijective (fun h => residue (noisy M x h)) (by
    apply Function.Injective.bijective_of_finite
    intro a b h
    funext i
    have eq := congrFun h i
    simp only [residue,noisy,PointCount.Prefix.plus,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,ZMod.natCast_zmod_val] at eq
    exact ((ZMod.isUnit_iff_coprime M e).mpr hM.symm).mul_left_cancel (add_left_cancel eq))

theorem outside_noise_l2 {M : ℕ} (cop : e.Coprime M) (x y : Vector9)
    (u : Extra e → ℂ) :
    (∑ a : Extra e, ‖∑ b, u b * ∑ r ∈ exactOrder e,
      Sampling.wave (dot (noisy M x a) (noisy M y b)) (r.val:ℝ)‖^2) ≤
      (e:ℝ)^11 * ∑ b, ‖u b‖^2 := by
  let A := noisePerm cop x
  let B := noisePerm cop y
  have eq (z : Extra e) :
      (∑ b, u (B.symm b) * extraKernel (A z) b) =
        ∑ b, u b * ∑ r ∈ exactOrder e,
          Sampling.wave (dot (noisy M x z) (noisy M y b)) (r.val:ℝ) := by
    rw [← B.sum_comp (fun b => u (B.symm b) * extraKernel (A z) b)]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun b _ => congrArg (u b * ·) (extraKernel_eq e _ _)
  have hi := outside_l2 (fun b => u (B.symm b))
  rw [← A.sum_comp (fun z => ‖∑ b, u (B.symm b) * extraKernel z b‖^2),
      B.symm.sum_comp (fun b => ‖u b‖^2)] at hi
  simpa only [eq] using hi


open PointCount SieveData

/-- At fixed old chart classes, the entire group over q = e q₀
has the squared counting-measure bound R⁴ K² e¹¹. The test
function may depend arbitrarily on the added residue. -/
theorem outside_group_l2 {i : ℕ} {x y : Vector9} (hi : i < 16)
    (cop : e.Coprime M) (o z t : Prefix.Param)
    (hx : Prefix.Cong M x (Paper.prefixChart (Prefix.plus o (J^i) z)))
    (hy : Prefix.Cong M y (Paper.prefixChart (Prefix.plus o (J^i) t)))
    (f : Extra e → ℂ) :
    (∑ a : Extra e, ‖∑ b, f b * ∑ r ∈ outside ((J^i)^2 * J) e,
      Sampling.wave (dot (noisy M x a) (noisy M y b)) (r.val:ℝ)‖^2) ≤
      (((J^i)^2 * Paper.prefixKernel z t : ℕ):ℝ)^2 *
        ((e:ℝ)^11 * ∑ b, ‖f b‖^2) := by
  let c := (J^i)^2 * Paper.prefixKernel z t
  let G := fun a b : Extra e => ∑ r ∈ exactOrder e,
    Sampling.wave (dot (noisy M x a) (noisy M y b)) (r.val:ℝ)
  have eq (a : Extra e) :
      (∑ b, f b * ∑ r ∈ outside ((J^i)^2 * J) e,
        Sampling.wave (dot (noisy M x a) (noisy M y b)) (r.val:ℝ)) =
      (c : ℂ) * ∑ b, f b * G a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [outside_kernel hi (NeZero.pos e) cop o z t
      ((noisy_cong M x a).trans hx) ((noisy_cong M y b).trans hy)]
    exact mul_left_comm _ _ _
  simp_rw [eq,norm_mul,Complex.norm_natCast,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (outside_noise_l2 cop x y f) (sq_nonneg _)

end FiniteBorsuk.HeightArc
