import FiniteBorsuk.HeightBlocks

/-!
All the centers of order dividing R²J use the same grid. After
summing their characters, the two independent residue averages
reduce to the coupling of the child digits.
-/
noncomputable section
open PointCount SieveData Configuration
open scoped Classical
namespace FiniteBorsuk.Height
open RealTransfer.Arc HeightArc
attribute [local instance] Sieve.vectorEq

def characterBlock (A B : Finset Vector9) (L i : ℕ) (t : Tags (J^i)) (G : Finset Center)
    (u v : Tags J) :=
  (∑ a ∈ childSites L i t u, ∑ b ∈ childSites L i t v,
    (∑ r ∈ G, Sampling.wave (dot a b) (r.val:ℝ)) * (contact A B L a b : ℂ)) /
      (((childSites L i t u).card:ℂ) * (childSites L i t v).card)

private theorem disintegrate {ι : Type} [Fintype ι] (d : ι → ℕ) (c : ℕ)
    (hc : ∀ u, c = Fintype.card ι * d u) (f : ι → ι → ℂ) :
    (∑ u, ∑ v, f u v) / (c:ℂ)^2 =
      (∑ u, ∑ v, f u v / ((d u:ℂ)*d v)) / (Fintype.card ι:ℂ)^2 := by
  conv_lhs => rw [Finset.sum_div]
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_lhs => rw [Finset.sum_div]
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e : (c:ℂ)^2 = ((d u:ℂ)*d v)*(Fintype.card ι:ℂ)^2 := by
    rw [sq,show (c:ℂ) * c = ((Fintype.card ι * d u:ℕ):ℂ) * ((Fintype.card ι * d v:ℕ):ℂ)
      from congrArg₂ (· * ·) (congrArg Nat.cast (hc u)) (congrArg Nat.cast (hc v))]
    push_cast
    ring
  rw [e,div_mul_eq_div_div]

variable {i L : ℕ}

theorem group_average (A B : Finset Vector9) (hi : i < 16) (hL : 0 < L) (d : M ∣ L)
    (t : Tags (J^i)) (G : Finset Center) :
    (∑ r ∈ G, contribution A B L i t r) =
    (∑ u, ∑ v, characterBlock A B L i t G u v) / (Fintype.card (Tags J):ℂ)^2 := by
  rw [grouped,split_double hi]
  exact disintegrate _ _ (split_sites hi hL d t) _

theorem principal_block (A B : Finset Vector9) (hi : i < 16) (t : Tags (J^i)) (u v : Tags J) :
    characterBlock A B M i t (HeightArc.centers ((J^i)^2 * J)) u v =
      ((J:ℂ)^i)^2 * ((kernel u v *
        pairMass incidence (childMean A M i t u) (childMean B M i t v) : ℝ) : ℂ) := by
  rw [characterBlock,child_contacts A B Paper.prefix_modulus_pos]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  rw [← mul_assoc,← mul_div_assoc,Finset.mul_sum]
  refine congrArg₂ (fun a b : ℂ => a / b) ?_ rfl
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [digit_character (u := u) (v := v) (t := t) hi
    (HeightArc.mem_permitted.mp ha).2 (HeightArc.mem_permitted.mp hb).2]

theorem principal_group (A B : Finset Vector9) (hi : i < 16) (t : Tags (J^i)) :
    (∑ r ∈ HeightArc.centers ((J^i)^2 * J), contribution A B M i t r) =
      ((J:ℂ)^i)^2 * (mainTerm A B M i t : ℂ) := by
  rw [group_average A B hi Paper.prefix_modulus_pos (dvd_refl M),mainTerm,Coupling.total_sum]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [← mul_div_assoc,Finset.mul_sum]
  refine congrArg₂ (fun a b : ℂ => a / b) ?_ rfl
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => principal_block A B hi t u v

end FiniteBorsuk.Height
