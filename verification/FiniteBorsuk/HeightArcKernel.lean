import FiniteBorsuk.HeightArcSampling

/-!
The arithmetic operator bound of Section 7.3 on the literal residue
classes modulo L in a sieve prefix. First average over the two independent
noises. Then use the common fiber count to remove all lift coordinates
from the statement.
-/

noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount PointCount.Prefix Configuration SieveData
open scoped Classical
attribute [local instance] Sieve.vectorEq

private theorem noise_bound {α β : Type} (s : Finset α) (t : Finset β)
    {d : ℝ} (hd : 0 ≤ d) (K : α × β → α × β → ℂ)
    (h : ∀ a b (g : α → ℂ), d * ∑ x ∈ s, ‖∑ y ∈ s, g y * K (x,a) (y,b)‖^2 ≤
       (s.card : ℝ)^2 * ∑ y ∈ s, ‖g y‖^2) (f : α × β → ℂ) :
    d * (∑ i ∈ s ×ˢ t, ‖∑ j ∈ s ×ˢ t, f j * K i j‖^2) ≤
       ((s ×ˢ t).card : ℝ)^2 * ∑ j ∈ s ×ˢ t, ‖f j‖^2 := by
  let G := fun a b x => ∑ y ∈ s, f (y,b) * K (x,a) (y,b)
  have one (a : β) :
      d * (∑ x ∈ s, ‖∑ b ∈ t, G a b x‖^2) ≤
        (t.card:ℝ) * ((s.card:ℝ)^2 * ∑ b ∈ t, ∑ y ∈ s, ‖f (y,b)‖^2) := by
    have lo (x : α) : ‖∑ b ∈ t, G a b x‖^2 ≤ t.card * ∑ b ∈ t, ‖G a b x‖^2 := by
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le t _) 2).trans
      simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun b => ‖G a b x‖)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => lo x) hd).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => h a b (fun y => f (y,b))
  have eq (x : α) (a : β) :
      (∑ j ∈ s ×ˢ t, f j * K (x,a) j) = ∑ b ∈ t, G a b x := by
    rw [Finset.sum_product,Finset.sum_comm]
  rw [Finset.sum_product,Finset.sum_comm]
  simp only [eq]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun a _ => one a).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul, Finset.sum_product,
    Finset.sum_comm (s := s)]
  exact le_of_eq (by ring)

private theorem descend_bound {α β : Type} (s : Finset α) (t : Finset β)
    {d : ℝ} {n : ℕ} (hn : 0 < n) (π : α → β)
    (hπ : ∀ f : β → ℂ, (∑ i ∈ s, f (π i)) = (n:ℂ) * ∑ x ∈ t, f x)
    (hπ' : ∀ f : β → ℝ, (∑ i ∈ s, f (π i)) = (n:ℝ) * ∑ x ∈ t, f x)
    (K : β → β → ℂ)
    (h : ∀ f : α → ℂ, d * (∑ i ∈ s, ‖∑ j ∈ s, f j * K (π i) (π j)‖^2) ≤
       (s.card:ℝ)^2 * ∑ j ∈ s, ‖f j‖^2) (f : β → ℂ) :
    d * (∑ x ∈ t, ‖∑ y ∈ t, f y * K x y‖^2) ≤ (t.card:ℝ)^2 * ∑ y ∈ t, ‖f y‖^2 := by
  have sz : (s.card:ℝ) = n * (t.card:ℝ) := by simpa using hπ' (fun _ => (1:ℝ))
  have hi := h (f ∘ π)
  have eq (i : α) :
      (∑ j ∈ s, (f ∘ π) j * K (π i) (π j)) = (n:ℂ) * ∑ y ∈ t, f y * K (π i) y :=
    hπ (fun y => f y * K (π i) y)
  simp only [eq,norm_mul,Complex.norm_natCast,mul_pow] at hi
  simp only [Function.comp_apply] at hi
  rw [← Finset.mul_sum,hπ' (fun x => ‖∑ y ∈ t, f y * K x y‖^2),sz,
    hπ' (fun y => ‖f y‖^2)] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^3 by positivity)
  convert hi using 1 <;> ring

private theorem wrap_wave {L : ℕ} (r : Center) (hq : r.val.den ∣ L)
    (a x y : Vector9) :
    Sampling.wave (dot (wrap a L x) (wrap a L y)) (r.val:ℝ) =
      Sampling.wave (dot x y) (r.val:ℝ) := by
  have eq := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hq)
    ((wrap_cong a L x).symm.dot (wrap_cong a L y).symm)
  rw [center_wave,center_wave]
  exact ang_eq r eq

/-- All reduced centers. Both finite norms on the left use counting
measure. Equivalently the averaging operator has squared norm at most
1/(q/gcd(q,4R²))⁷ on its uniform probability space. -/
theorem arithmetic_l2 {L i : ℕ} (r : Center) (hL : 0 < L)
    (d : M ∣ L) (hq : r.val.den ∣ L) (hi : i < 16)
    (o : Param) (a : Vector9) (f : Vector9 → ℂ) :
    (reduced r (J^i):ℝ)^7 *
      (∑ x ∈ permitted L (J^i) o a, ‖∑ y ∈ permitted L (J^i) o a,
         f y * Sampling.wave (dot x y) (r.val:ℝ)‖^2) ≤
      ((permitted L (J^i) o a).card:ℝ)^2 * ∑ y ∈ permitted L (J^i) o a, ‖f y‖^2 := by
  let R := J^i
  have hr := Paper.scale_dvd_half hi.le
  obtain ⟨x,y,w,g,hc,hl⟩ := lifted_seven r hL d hq hi
  let P := Prefix.chart x y w g
  let π := output L R o a P
  refine descend_bound (domain L R) (permitted L R o a) (multiplicity_pos hL d hr) π
    ?_ ?_ (fun x y => Sampling.wave (dot x y) (r.val:ℝ)) ?_ f
  · intro f
    simpa only [nsmul_eq_mul] using output_sum hL d hr hc o a f
  · intro f
    simpa only [nsmul_eq_mul] using output_sum hL d hr hc o a f
  · intro F
    refine noise_bound (params 0 (L/R)) (Finset.univ : Finset (Noise L))
      (by positivity) (fun a b => Sampling.wave (dot (π a) (π b)) (r.val:ℝ)) ?_ F
    intro j k f'
    let N := fun j : Noise L => fun l => (M:ℤ) * digits j l
    have eq (z : Param) (e : Noise L) : π (z,e) =
        wrap a L (shift x y w g R o (N e) z) := by
      simp only [π,output,P,shift]
      apply congrArg (wrap a L)
      funext l
      simp only [plus,N,one_mul]
    simp only [eq,wrap_wave r hq,params_card,Nat.cast_pow,← pow_mul]
    exact hl o 0 0 (N j) (N k) f'

end FiniteBorsuk.HeightArc
