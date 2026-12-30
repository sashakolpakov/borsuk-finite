import FiniteBorsuk.RealSharpTransfer
import FiniteBorsuk.DoubleCap
import FiniteBorsuk.RationalMetric

/-!
# A finite rational counterexample from the transfer theorem

Apply the cap bound before choosing the finite family. The representatives
are already integral, so the rational projector construction applies
directly. This proof gives no bound on their number or height.
-/

noncomputable section
open MeasureTheory
open scoped Classical
namespace FiniteBorsuk.RealSharp

theorem integer_family :
    ∃ s : Finset (IV 9), representatives s ∧ 45 * indNumber s < s.card := by
  have bound : alpha 9 ≤ 1 - 177 / (128 * Real.sqrt 2) := by
    apply csSup_le (areas_nonempty 9)
    rintro _ ⟨A,hA,hind,rfl⟩
    exact RealCap.order_nine volume A hA.nullMeasurableSet hind
  have lt : sInf (ratios 9) < 1 / 45 := by
    rw [finite_transfer 9 (by decide)]
    exact bound.trans_lt Finite44.cap_lt
  obtain ⟨_,⟨s,hs,rfl⟩,small⟩ := exists_lt_of_csInf_lt (ratios_nonempty 9) lt
  have hp : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.1.card_pos
  rw [ratio,div_lt_div_iff₀ hp (by norm_num),one_mul,mul_comm] at small
  exact ⟨s,hs,by exact_mod_cast small⟩

theorem force_pair {s : Finset (IV 9)} (small : 45 * indNumber s < s.card)
    (c : ↥s → Fin 45) : ∃ i j, c i = c j ∧ Configuration.dot i.val j.val = 0 := by
  by_contra! none
  let F := fun a => Finset.univ.filter fun i : ↥s => c i = a
  have bound (a : Fin 45) : (F a).card ≤ indNumber s := by
    let t := (F a).image (fun i => i.val)
    have e : t.card = (F a).card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← e]
    apply card_le_indNumber
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact i.prop
    · intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      have ne := none i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      rw [Configuration.dot,← Fin.sum_univ_def] at ne
      exact ne
  have eq : (Finset.univ : Finset ↥s).card = ∑ a : Fin 45, (F a).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (fun _ _ => Finset.mem_univ _)
  have h := eq.le.trans (Finset.sum_le_sum (fun a _ => bound a))
  rw [Finset.card_univ,Fintype.card_coe,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  exact small.not_ge h

end FiniteBorsuk.RealSharp

namespace FiniteBorsuk

/-- A finite subset of ℚ⁴⁴ in the ordinary Euclidean metric, of diameter
√2, with no cover by 45 smaller-diameter sets. The cover can overlap. -/
theorem finite_dim_44_rational :
    ∃ S : Set (EuclideanSpace ℝ (Fin 44)), S.Finite ∧
      (∀ x ∈ S, ∀ i, ∃ q : ℚ, x i = (q : ℝ)) ∧
      Metric.diam S = Real.sqrt 2 ∧
      ¬ ∃ P : Fin 45 → Set (EuclideanSpace ℝ (Fin 44)), (⋃ a, P a) = S ∧
        ∀ a, Metric.diam (P a) < Metric.diam S := by
  obtain ⟨s,hs,small⟩ := RealSharp.integer_family
  exact ⟨_, RationalProjector.obstruction (fun i : ↥s => i.val)
    (fun i => hs.2.1 i.val i.prop) (RealSharp.force_pair small)⟩

end FiniteBorsuk
