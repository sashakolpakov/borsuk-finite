module

public import FiniteBorsuk.BicliqueSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Inverting the radial sum over positive integer multiples. For
dimension at least two the tail has total mass less than one. Thus a
uniform bound on the normalized primitive count and the limit of the
normalized lattice count determine the primitive limit by contraction. -/

@[expose] public noncomputable section

open Filter Finset
open scoped Topology

namespace Biclique

def coeff (d n : ℕ) : ℝ := (((n : ℝ)+2)^d)⁻¹

/-- The ordinary zeta series at a positive integral argument. -/
def zeta (d : ℕ) : ℝ := 1 + ∑' n : ℕ, coeff d n

theorem coeff_pos (d n : ℕ) : 0 < coeff d n := by unfold coeff; positivity

theorem zeta_pos (d : ℕ) : 0 < zeta d :=
  add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (fun n => (coeff_pos d n).le))

variable {d : ℕ}

theorem coeff_summable (hd : 2 ≤ d) : Summable (coeff d) := by
  have h := (Real.summable_nat_pow_inv.mpr (show 1 < d from hd)).comp_injective
    (show Function.Injective (fun n : ℕ => n+2) from fun _ _ he => Nat.add_right_cancel he)
  simpa [Function.comp_def,coeff] using! h

theorem coeff_total (hd : 2 ≤ d) : ∑' n : ℕ, coeff d n ≤ 3/4 := by
  have estimate (n : ℕ) : ∑ i ∈ range (n+1), coeff d i ≤ 3/4 - 1/((n:ℝ)+2) := by
    induction n with
    | zero =>
      simp only [zero_add, sum_range_one, coeff, Nat.cast_zero]
      norm_num
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
      exact (inv_anti₀ (by norm_num : (0:ℝ)<2^2) h).trans (by norm_num)
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have h : coeff d (n+1) ≤ 1/((n:ℝ)+2) - 1/((n:ℝ)+1+2) := by
        unfold coeff
        rw [Nat.cast_add,Nat.cast_one]
        refine (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hd)).trans ?_
        field_simp
        linarith
      linarith
  apply (coeff_summable hd).tsum_le_of_sum_range_le
  rintro (_ | n)
  · norm_num
  · exact (estimate n).trans (sub_le_self _ (by positivity))

private theorem residual {u : ℝ → ℝ} {L C : ℝ} (hd : 2 ≤ d)
    (hL : 0 ≤ L) (hu : ∀ x > 0, u x ≤ C)
    (he : ∀ ε > 0, ∀ᶠ x in atTop, u x ≤ L + ε) :
    Tendsto (fun x => ∑' n, coeff d n * max (u (x/((n:ℝ)+2))-L) 0) atTop (𝓝 0) := by
  let f (x : ℝ) (n : ℕ) := coeff d n * max (u (x/((n:ℝ)+2))-L) 0
  have bound : Summable (fun n => coeff d n * max C 0) := (coeff_summable hd).mul_right _
  have pointwise (n : ℕ) : Tendsto (fun x => f x n) atTop (𝓝 0) := by
    have l : Tendsto (fun x => max (u x-L) 0) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [he (ε/2) (by positivity)] with x hx
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith) hε
    have lt : Tendsto (fun x : ℝ => x/((n:ℝ)+2)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    simpa [f,Function.comp_def] using (l.comp lt).const_mul (coeff d n)
  have dom : ∀ᶠ x : ℝ in atTop, ∀ n, ‖f x n‖ ≤ coeff d n * max C 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    intro n
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (coeff_pos d n).le (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le_max ((sub_le_self _ hL).trans (hu _ (by positivity))) le_rfl) (coeff_pos d n).le
  simpa [f] using tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ))
    bound pointwise dom

/-- If a bounded function on positive radii has convergent radial sum,
the limit of the function is the limit of the sum divided by zeta. -/
theorem radial_limit (hd : 2 ≤ d) {p : ℝ → ℝ} {C a : ℝ}
    (bound : ∀ x > 0, |p x| ≤ C)
    (lim : Tendsto (fun x => p x + ∑' n, coeff d n * p (x/((n:ℝ)+2))) atTop (𝓝 a)) :
    Tendsto p atTop (𝓝 (a/zeta d)) := by
  let b := a/zeta d
  let u (x : ℝ) := |p x-b|
  let M := C+|b|
  have hu (x : ℝ) (hx : 0 < x) : u x ≤ M :=
    (abs_sub _ _).trans (add_le_add_left (bound x hx) _)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu _ one_pos)
  have hζ := coeff_summable hd
  have aux (x : ℝ) (hx : 0 < x) (L : ℝ) (hL : 0 ≤ L) :
      u x ≤ |(p x + ∑' n, coeff d n * p (x/((n:ℝ)+2)))-a| +
        (∑' n, coeff d n * max (u (x/((n:ℝ)+2))-L) 0) + (3/4)*L := by
    let w (n : ℕ) := p (x/((n:ℝ)+2))
    have hw : Summable (fun n => coeff d n * w n) := by
      refine (hζ.mul_right C).of_norm_bounded fun n => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (coeff_pos _ _)]
      exact mul_le_mul_of_nonneg_left (bound _ (by positivity)) (coeff_pos _ _).le
    have h1 : Summable (fun n => coeff d n * (w n - b)) := by
      simpa only [mul_sub] using hw.sub (hζ.mul_right b)
    have h2 : Summable (fun n => coeff d n * max (u (x/((n:ℝ)+2))-L) 0) := by
      refine (hζ.mul_right M).of_norm_bounded fun n => ?_
      have hp := (coeff_pos d n).le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le ((sub_le_self _ hL).trans (hu _ (by positivity))) hM) hp
    have h3 : |∑' n, coeff d n * (w n-b)| ≤
        (∑' n, coeff d n * max (u (x/((n:ℝ)+2))-L) 0) + (3/4)*L := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm h1.norm).trans ?_
      have hL' := hζ.mul_right L
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right (coeff_total hd) hL) _)
      rw [← tsum_mul_right,← h2.tsum_add hL']
      refine h1.norm.tsum_le_tsum (fun n => ?_) (h2.add hL')
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (coeff_pos _ _),← mul_add]
      apply mul_le_mul_of_nonneg_left _ (coeff_pos _ _).le
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    have id : p x - b = (p x + ∑' n, coeff d n * w n) - a -
        ∑' n, coeff d n * (w n-b) := by
      simp_rw [mul_sub]
      rw [hw.tsum_sub (hζ.mul_right b),tsum_mul_right]
      have eq : (1 + ∑' n, coeff d n) * b = a := mul_div_cancel₀ a (zeta_pos d).ne'
      linarith
    unfold u
    rw [id,add_assoc]
    exact (abs_sub _ _).trans (add_le_add_right h3 _)
  have iteration (n : ℕ) : ∀ ε > 0, ∀ᶠ x in atTop, u x ≤ (3/4:ℝ)^n*M + ε := by
    induction n with
    | zero =>
      intro ε hε
      rw [pow_zero,one_mul]
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact (hu x hx).trans (le_add_of_nonneg_right hε.le)
    | succ n ih =>
      intro ε hε
      let L := (3/4:ℝ)^n * M
      have hL : 0 ≤ L := by unfold L; positivity
      have h := residual hd hL hu ih
      filter_upwards [eventually_gt_atTop (0:ℝ),
        (Metric.tendsto_nhds.mp lim (ε/2) (by positivity)),
        h.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with x hx h1 h2
      rw [Real.dist_eq] at h1
      have h0 := aux x hx L hL
      rw [pow_succ]
      unfold L at h0 h2
      linarith only [h0,h1,h2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_const M
  rw [zero_mul] at hs
  obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  filter_upwards [iteration n (ε/2) (by positivity)] with x hx
  rw [Real.dist_eq]
  exact hx.trans_lt (by linarith)

end Biclique

end

/-! Rational lines and their heights. Choosing the shortest integral
representative gives one of the two primitive generators. Every nonzero
integral point is encoded by a line, a positive multiplier and a sign. -/

@[expose] public noncomputable section

open Set Module Submodule
open scoped Classical

namespace Biclique

def points (P : Plane) (B : ℝ) : Finset E :=
  (grid_finite B).toFinset.filter (fun x => x ∈ P)

def vectors (P : Plane) (B : ℝ) := (points P B).erase 0

def lines (P : Plane) (B : ℝ) :=
  (vectors P B).image (fun x => ℝ ∙ x)

def Ray (L : Plane) := Rational L ∧ finrank ℝ L = 1

variable {P L : Plane} {x : E} {B : ℝ}

@[simp] theorem mem_points : x ∈ points P B ↔ x ∈ grid ∧ ‖x‖ ≤ B ∧ x ∈ P := by
  simp [points, and_assoc]

@[simp] theorem mem_vectors : x ∈ vectors P B ↔ x ≠ 0 ∧ x ∈ grid ∧ ‖x‖ ≤ B ∧ x ∈ P := by
  simp [vectors]

theorem Ray.exists_shortest (h : Ray L) :
    ∃ x : E, (x ∈ grid ∧ x ∈ L ∧ x ≠ 0) ∧
      ∀ y ∈ {y : E | y ∈ grid ∧ y ∈ L ∧ y ≠ 0}, ‖x‖ ≤ ‖y‖ := by
  apply shortest (s := {x : E | x ∈ grid ∧ x ∈ L ∧ x ≠ 0}) (fun _ hx => hx.1)
  by_contra he
  have le : L ≤ ⊥ := by
    conv_lhs => rw [← show span ℝ _ = L from h.1]
    apply span_le.mpr
    exact fun y hy => show y = 0 from Classical.byContradiction fun h0 => he ⟨y,hy.1,hy.2,h0⟩
  have hd := h.2
  rw [eq_bot_iff.mpr le,finrank_bot] at hd
  contradiction

def rep (L : Plane) : E := if h : Ray L then h.exists_shortest.choose else 0

def height (L : Plane) := ‖rep L‖

theorem Ray.spec (h : Ray L) : rep L ∈ grid ∧ rep L ∈ L ∧ rep L ≠ 0 := by
  rw [rep,dite_eq_left h]
  exact h.exists_shortest.choose_spec.1

theorem Ray.minimal (h : Ray L) (hx : x ∈ grid) (hL : x ∈ L) (hne : x ≠ 0) :
    height L ≤ ‖x‖ := by
  rw [height,rep,dite_eq_left h]
  exact h.exists_shortest.choose_spec.2 x ⟨hx,hL,hne⟩

theorem Ray.one (h : Ray L) : 1 ≤ height L := separated h.spec.1 h.spec.2.2

theorem Ray.spans (h : Ray L) : ℝ ∙ rep L = L :=
  (eq_span_singleton_of_mem_of_finrank_eq_one h.2 h.spec.2.1 h.spec.2.2).symm

/-- Lattice points on a rational line are integer multiples of its
shortest nonzero point. -/
theorem Ray.multiple (h : Ray L) (hx : x ∈ grid) (hL : x ∈ L) :
    ∃ j : ℤ, (j:ℝ) • rep L = x := by
  have hm : x ∈ ℝ ∙ rep L := h.spans.symm ▸ hL
  obtain ⟨t,ht⟩ := mem_span_singleton.mp hm
  refine ⟨⌊t⌋,?_⟩
  have hz : (⌊t⌋:ℝ) • rep L ∈ grid := by
    rw [Int.cast_smul_eq_zsmul]
    exact grid.smul_mem _ h.spec.1
  have hv := L.smul_mem (⌊t⌋:ℝ) h.spec.2.1
  by_contra hn
  have low := h.minimal (grid.sub_mem hx hz) (L.sub_mem hL hv) (sub_ne_zero.mpr (Ne.symm hn))
  rw [← ht,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ t - ↑⌊t⌋ from Int.fract_nonneg t)] at low
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h.spec.2.2)
    (Int.fract_lt_one t)).not_ge low

theorem ray_span (hx : x ∈ grid) (hne : x ≠ 0) : Ray (ℝ ∙ x) :=
  ⟨rational_span (singleton_subset_iff.mpr hx),finrank_span_singleton hne⟩

theorem mem_lines : L ∈ lines P B ↔ Ray L ∧ L ≤ P ∧ height L ≤ B := by
  unfold lines
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h0,hg,hB,hP⟩ := mem_vectors.mp hx
    have hr := ray_span hg h0
    exact ⟨hr,(span_singleton_le_iff_mem _ _).mpr hP,
      (hr.minimal hg (mem_span_singleton_self x) h0).trans hB⟩
  · rintro ⟨hr,hl,hB⟩
    exact ⟨rep L,mem_vectors.mpr ⟨hr.spec.2.2,hr.spec.1,hB,hl hr.spec.2.1⟩,hr.spans⟩

theorem lines_mono {Q : Plane} (h : Q ≤ P) (B : ℝ) : lines Q B ⊆ lines P B := by
  intro L hL
  obtain ⟨hr,hle,hB⟩ := mem_lines.mp hL
  exact mem_lines.mpr ⟨hr,hle.trans h,hB⟩

private def mult (n : ℕ) (b : Bool) : ℝ := if b then n+1 else -((n:ℝ)+1)

private theorem abs_mult (n : ℕ) (b : Bool) : |mult n b| = n+1 := by
  cases b <;> simp only [mult,Bool.false_eq_true,↓reduceIte,abs_neg,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]

private theorem mult_inj {m n : ℕ} {a b : Bool} (he : mult m a = mult n b) : m=n ∧ a=b := by
  have h := congrArg abs he
  rw [abs_mult,abs_mult] at h
  have hm : m = n := by exact_mod_cast add_right_cancel h
  refine ⟨hm,?_⟩
  subst m
  cases a <;> cases b <;> simp [mult] at he ⊢ <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem mult_surj {j : ℤ} (hne : j ≠ 0) : ∃ n b, mult n b = (j:ℝ) := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(-j).toNat-1,false,?_⟩
    have eq : -((( -j).toNat-1 : ℕ) : ℤ) - 1 = j := by omega
    simp only [mult,Bool.false_eq_true,↓reduceIte,neg_add]
    exact_mod_cast eq
  · refine ⟨j.toNat-1,true,?_⟩
    have eq : ((j.toNat-1 : ℕ) : ℤ) + 1 = j := by omega
    simp only [mult,↓reduceIte]
    exact_mod_cast eq

private theorem mem_level {n : ℕ} {b : Bool} (h : Ray L) (hl : L ≤ P) :
    mult n b • rep L ∈ vectors P B ↔ height L ≤ B/((n:ℝ)+1) := by
  have hn : mult n b ≠ 0 := abs_pos.mp (by rw [abs_mult]; positivity)
  have hg : mult n b • rep L ∈ grid := by
    have hz := grid.add_mem (grid.smul_mem (n:ℤ) h.spec.1) h.spec.1
    rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hz
    cases b <;> simp only [mult,Bool.false_eq_true,↓reduceIte,neg_smul,add_smul,one_smul]
    · exact grid.neg_mem hz
    · exact hz
  rw [mem_vectors,norm_smul,Real.norm_eq_abs,abs_mult,le_div_iff₀ (by positivity)]
  simp [smul_ne_zero hn h.spec.2.2,hg,P.smul_mem (mult n b) (hl h.spec.2.1),height,mul_comm]

/-- Each line contributes the points of its two rays at positive integral scales. -/
theorem vector_count (P : Plane) (B : ℝ) :
    ((vectors P B).card:ℝ) = 2 * ∑' n : ℕ, ((lines P (B/((n:ℝ)+1))).card:ℝ) := by
  let S (n : ℕ) := lines P (B/((n:ℝ)+1))
  let N := Finset.range (⌊B⌋₊ + 1)
  have bounded (n : ℕ) (h : (S n).Nonempty) : n ∈ N := by
    obtain ⟨L,hL⟩ := h
    obtain ⟨hr,_,hb⟩ := mem_lines.mp hL
    have hx := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (hr.one.trans hb)
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
  let T := N.sigma (fun n => (S n) ×ˢ (Finset.univ : Finset Bool))
  let f (z : Σ _ : ℕ, Plane × Bool) := mult z.1 z.2.2 • rep z.2.1
  have eq : T.card = (vectors P B).card := by
    refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
    · rintro ⟨n,L,b⟩ hz
      obtain ⟨hr,hl,hb⟩ := mem_lines.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).1
      exact (mem_level hr hl).mpr hb
    · rintro ⟨n,L,b⟩ hz ⟨m,M,a⟩ hu he
      obtain ⟨hl,_,_⟩ := mem_lines.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hz).2).1
      obtain ⟨hm,_,_⟩ := mem_lines.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hu).2).1
      change mult n b • rep L = mult m a • rep M at he
      have eq' := congrArg (fun x : E => ℝ ∙ x) he
      have hn : mult n b ≠ 0 := abs_pos.mp (by rw [abs_mult]; positivity)
      have hm' : mult m a ≠ 0 := abs_pos.mp (by rw [abs_mult]; positivity)
      rw [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn),
        span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hm'), hl.spans, hm.spans] at eq'
      change L = M at eq'
      subst M
      obtain ⟨rfl,rfl⟩ := mult_inj (smul_left_injective ℝ hl.spec.2.2 he)
      rfl
    · intro x hx
      obtain ⟨h0,hg,_,hp⟩ := mem_vectors.mp hx
      have hr := ray_span hg h0
      have hle := (span_singleton_le_iff_mem _ _).mpr hp
      obtain ⟨j,hj⟩ := hr.multiple hg (mem_span_singleton_self _)
      have hj0 : j ≠ 0 := by rintro rfl; simp [h0.symm] at hj
      obtain ⟨n,b,hn⟩ := mult_surj hj0
      have hz : ℝ ∙ x ∈ S n := mem_lines.mpr ⟨hr,hle,
        (mem_level (n:=n) (b:=b) hr hle).mp (by rw [hn,hj]; exact hx)⟩
      refine ⟨⟨n,ℝ ∙ x,b⟩, Finset.mem_sigma.mpr
        ⟨bounded n ⟨_,hz⟩, Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩⟩,?_⟩
      change mult n b • rep (ℝ ∙ x) = x
      rw [hn,hj]
  have hsum : ∑' n : ℕ, ((S n).card:ℝ) = ∑ n ∈ N, ((S n).card:ℝ) := by
    apply tsum_eq_sum
    intro n hn
    simp [Finset.not_nonempty_iff_eq_empty.mp (mt (bounded n) hn)]
  change _ = 2 * ∑' n : ℕ, ((S n).card:ℝ)
  rw [hsum,← eq]
  simp [T,Finset.card_sigma,Finset.mul_sum,mul_comm]

end Biclique

end

/-! The fixed-plane line density. Mathlib gives the lattice count for
a homogeneous gauge of degree equal to the dimension. We use the
gauge norm to that power and then remove positive integer multiples. -/

@[expose] public noncomputable section

open Set Module Submodule Metric MeasureTheory Filter
open scoped Classical Topology

namespace Biclique

def ballVolume (d : ℕ) := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

def coeffLine (d : ℕ) := ballVolume d / (2*zeta d)

theorem ballVolume_pos (d : ℕ) : 0 < ballVolume d := by
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne'
    measure_closedBall_lt_top.ne

theorem coeffLine_pos (d : ℕ) : 0 < coeffLine d :=
  div_pos (ballVolume_pos _) (mul_pos two_pos (zeta_pos _))

variable {d : ℕ} {P : Plane}

private theorem vol_eq (hd : 0 < d) (rank : finrank ℝ P = d) :
    volume.real (closedBall (0:P) 1) = ballVolume d := by
  let _ : Nontrivial P := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [ballVolume, measureReal_def, measureReal_def, InnerProductSpace.volume_closedBall,
    InnerProductSpace.volume_closedBall,rank,finrank_euclideanSpace_fin]

private theorem card_id (hd : 0 < d) {B : ℝ} (hb : 0 ≤ B) (P : Plane) :
    Nat.card ({x ∈ (Set.univ : Set P) | ‖x‖^d ≤ B^d} ∩ lattice P : Set P) =
    (points P B).card := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  refine Set.BijOn.ncard_eq (f := (Subtype.val : P → E)) ⟨?_,Subtype.val_injective.injOn,?_⟩
  · intro x hx
    exact mem_points.mpr ⟨hx.2,
      (pow_le_pow_iff_left₀ (norm_nonneg x) hb hd.ne').mp hx.1.2,x.property⟩
  · intro x hx
    obtain ⟨hg,hl,hp⟩ := mem_points.mp hx
    exact ⟨⟨x,hp⟩,⟨⟨trivial,pow_le_pow_left₀ (norm_nonneg x) hl d⟩,hg⟩,rfl⟩

theorem lattice_density (hd : 0 < d) (hr : Rational P) (rank : finrank ℝ P = d) :
    Tendsto (fun B : ℝ => ((vectors P B).card:ℝ)/B^d) atTop
      (𝓝 (ballVolume d / D P)) := by
  let _ : Nontrivial P := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let _ := hr.isZLattice
  have s : {x ∈ (Set.univ : Set P) | ‖x‖^d ≤ 1} = closedBall (0:P) 1 := by
    ext x
    simp only [mem_ofPred,mem_univ,true_and,mem_closedBall,dist_zero_right]
    simpa only [one_pow] using pow_le_pow_iff_left₀ (norm_nonneg x) zero_le_one hd.ne'
  have h := ZLattice.covolume.tendsto_card_le_div' (lattice P) (X := Set.univ)
    (F := fun x => ‖x‖^d) (fun _ _ _ _ => trivial)
    (by intro x r h; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,mul_pow,rank])
    (by rw [s]; exact isBounded_closedBall)
    (by rw [s]; exact measurableSet_closedBall)
    (by rw [s,frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
  rw [s,vol_eq hd rank] at h
  have tp : Tendsto (fun B : ℝ => B^d) atTop atTop := tendsto_pow_atTop hd.ne'
  have h' := (h.comp tp).sub tp.inv_tendsto_atTop
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with B hb
  have hz : 0 ∈ points P B := by simp [hb]
  simp only [Function.comp_apply,card_id hd hb,← Finset.card_erase_add_one hz,
    Nat.cast_add,Nat.cast_one,vectors,Pi.inv_apply]
  ring

theorem line_density (hd : 2 ≤ d) (hr : Rational P) (rank : finrank ℝ P = d) :
    Tendsto (fun B : ℝ => ((lines P B).card:ℝ)/B^d) atTop
      (𝓝 (coeffLine d / D P)) := by
  let a := ballVolume d / D P
  let p (B : ℝ) := ((lines P B).card:ℝ)/B^d
  have h := lattice_density (by omega : 0 < d) hr rank
  have sum (B : ℝ) (hB : 0 < B) :
      p B + (∑' n, coeff d n * p (B/((n:ℝ)+2))) = ((vectors P B).card:ℝ)/B^d/2 := by
    let q (n : ℕ) := ((lines P (B/((n:ℝ)+1))).card:ℝ)
    have sq : Summable q := by
      apply summable_of_ne_finset_zero (s := Finset.range (⌊B⌋₊+1))
      intro n hn
      have he : lines P (B/((n:ℝ)+1)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro L hL
        obtain ⟨ray,_,hl⟩ := mem_lines.mp hL
        have h1 := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (ray.one.trans hl)
        exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith))))
      simp [q,he]
    have eq (n : ℕ) : coeff d n * p (B/((n:ℝ)+2)) = q (n+1)/B^d := by
      unfold coeff p q
      rw [Nat.cast_add,Nat.cast_one,add_assoc (n:ℝ),one_add_one_eq_two,div_pow]
      field_simp
    rw [vector_count,show (∑' n : ℕ, ((lines P (B/((n:ℝ)+1))).card:ℝ)) =
      q 0 + ∑' n, q (n+1) from sq.tsum_eq_zero_add]
    simp_rw [eq]
    rw [tsum_div_const]
    have eq0 : q 0 = (lines P B).card := by simp [q]
    rw [eq0]
    unfold p
    ring
  have bound : ∃ C : ℝ, ∀ B > 0, |p B| ≤ C := by
    obtain ⟨R,hR⟩ := eventually_atTop.1
      (h.eventually (gt_mem_nhds (show ballVolume d / D P < a+1 by unfold a; linarith)))
    refine ⟨max (a+1) ((vectors P R).card:ℝ),?_⟩
    intro B hB
    have hle : |p B| ≤ ((vectors P B).card:ℝ)/B^d := by
      unfold p lines
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact Finset.card_image_le
    rcases le_total R B with h' | h'
    · exact hle.trans ((hR B h').le.trans (le_max_left _ _))
    · refine hle.trans (le_trans ?_ (le_max_right _ _))
      by_cases h1 : 1 ≤ B
      · apply div_le_of_le_mul₀ (by positivity) (by positivity)
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
        exact_mod_cast Finset.card_le_card (show vectors P B ⊆ vectors P R from by
          intro x hx
          obtain ⟨h0,hg,hl,hp⟩ := mem_vectors.mp hx
          exact mem_vectors.mpr ⟨h0,hg,hl.trans h',hp⟩)
      · have he : vectors P B = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨h0,hg,hl,_⟩ := mem_vectors.mp hx
          exact h1 ((separated hg h0).trans hl)
        simp [he]
  obtain ⟨C,hC⟩ := bound
  have hs := (h.div_const 2).congr' (show ∀ᶠ B : ℝ in atTop,
      ((vectors P B).card:ℝ)/B^d/2 =
      p B + ∑' n, coeff d n * p (B/((n:ℝ)+2)) by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    exact (sum B hB).symm)
  have ht := radial_limit hd hC hs
  rw [show ballVolume d / D P / 2 / zeta d = coeffLine d / D P by
    unfold coeffLine; ring] at ht
  exact ht

end Biclique
