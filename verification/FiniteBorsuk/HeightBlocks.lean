import FiniteBorsuk.HeightMainTerm
import FiniteBorsuk.HeightSiteDigits
import FiniteBorsuk.HeightGridIntegral

/-!
For any grid divisible by M, the uniform average in a prefix
splits as the uniform average of its child averages. We use the
same decomposition for the principal and outside-prime groups.
-/
noncomputable section
open PointCount SieveData Configuration MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

theorem Coupling.total_sum {ι : Type} [Fintype ι] (p : Coupling ι) (f : ι → ι → ℝ) :
    p.total f = (∑ u, ∑ v, p.K u v * f u v) / (Fintype.card ι : ℝ)^2 := by
  unfold total avg
  rw [← Finset.sum_div,sq,div_mul_eq_div_div]

theorem pair_sum (A B : Finset Vector9) {L : ℕ} (hL : 0 < L)
    (i : ℕ) (t w : Tags (J^i)) :
    pairMass incidence (siteField A L i t) (siteField B L i w) =
      (∑ a ∈ sites L i t, ∑ b ∈ sites L i w, contact A B L a b) /
      (((sites L i t).card:ℝ) * (sites L i w).card) := by
  have hi (a b : Vector9) : Integrable (fun z => occupancy A L a z.1 * occupancy B L b z.2) incidence :=
    pair_integrable (μ := incidence)
    (field_measurable _ _ _ _) (field_measurable _ _ _ _)
    (occupancy_range hL A a) (occupancy_range hL B b)
  unfold pairMass siteField
  simp_rw [div_mul_div_comm,Finset.sum_mul,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun a _ =>
    integrable_finsetSum (sites L i w) (fun b _ => hi a b))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  rfl

variable {i L : ℕ} {t : Tags (J^i)}

private theorem nonzero (i : ℕ) : 0 < 128*M^2*(J^i)^7 :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos Paper.prefix_modulus_pos))
    (Nat.pow_pos (Nat.pow_pos Paper.J_pos))

set_option maxRecDepth 4096 in
theorem sites_same (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L) (t w : Tags (J^i)) :
    (sites L i t).card = (sites L i w).card := by
  obtain ⟨k,e⟩ := d
  rw [e] at hL ⊢
  have hk : 0 < k := Nat.pos_of_mul_pos_left hL
  exact Nat.eq_of_mul_eq_mul_left (nonzero i)
    ((sites_size hi hk t).trans (sites_size hi hk w).symm)

set_option maxRecDepth 4096 in
theorem sites_positive (hi : i ≤ 16) (hL : 0 < L) (d : M ∣ L) (t : Tags (J^i)) :
    0 < (sites L i t).card := by
  obtain ⟨k,e⟩ := d
  rw [e] at hL ⊢
  have hk : 0 < k := Nat.pos_of_mul_pos_left hL
  exact Nat.pos_of_mul_pos_left ((sites_size hi hk t).symm ▸ Nat.pow_pos hL)

theorem split_sites (hi : i < 16) (hL : 0 < L) (d : M ∣ L)
    (t : Tags (J^i)) (u : Tags J) :
    (sites L i t).card = Fintype.card (Tags J) * (childSites L i t u).card := by
  have eq := sites_sum hi L t (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at eq
  refine eq.trans ?_
  have he (v : Tags J) : (sites L (i+1) (extend J i (t,v))).card =
      (childSites L i t u).card := sites_same (i := i+1) hi hL d _ _
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem child_contacts (A B : Finset Vector9) (hL : 0 < L)
    (t : Tags (J^i)) (u v : Tags J) :
    pairMass incidence (childMean A L i t u) (childMean B L i t v) =
      (∑ a ∈ childSites L i t u, ∑ b ∈ childSites L i t v, contact A B L a b) /
        (((childSites L i t u).card:ℝ)*(childSites L i t v).card) :=
  pair_sum A B hL _ _ _

theorem split_double {K : Type*} [AddCommMonoid K] (hi : i < 16)
    (L : ℕ) (t : Tags (J^i)) (f : Vector9 → Vector9 → K) :
    (∑ a ∈ sites L i t, ∑ b ∈ sites L i t, f a b) =
      ∑ u : Tags J, ∑ v : Tags J,
        ∑ a ∈ childSites L i t u, ∑ b ∈ childSites L i t v, f a b := by
  rw [sites_sum hi L t (fun a => ∑ b ∈ sites L i t, f a b)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_congr rfl fun a _ => sites_sum hi L t (f a)

end FiniteBorsuk.Height
