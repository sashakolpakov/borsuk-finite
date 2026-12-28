module

public import FiniteBorsuk.HurwitzConvolution

/-!
# Only one finite frame per frequency is needed

For a character of order q, the partition into equal rows and the
partition into ordinary q-residues already occur at precision q.
Pulling the two partitions back to the common Haar law proves equality
of their fiber probabilities at all finer precisions.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Finset
open FiniteBorsuk.RealTransfer
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
open scoped Classical

namespace FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete

lemma equal_partition_card {X H K : Type*} [Fintype H] [Fintype K] {π : X → H} {ρ : X → K}
    (hp : Function.Surjective π) (hr : Function.Surjective ρ)
    (he : ∀ x y, π x = π y ↔ ρ x = ρ y) : Fintype.card H = Fintype.card K := by
  choose a ha using hp
  let f := ρ ∘ a
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      simpa only [ha] using (he (a x) (a y)).mpr h
    · intro y
      obtain ⟨x,rfl⟩ := hr y
      exact ⟨π x,(he (a (π x)) x).mp (ha _)⟩
  exact Fintype.card_congr (Equiv.ofBijective f hf)

lemma reduceHom_surjective {i : Frequency} {s : ℕ} (h : precision i ≤ s) :
    Function.Surjective (reduceHom h) := by
  intro y
  obtain ⟨x,rfl⟩ := modOrder_surjective i y
  exact ⟨record s x,reduce_record h x⟩

lemma row_partition {i : Frequency} {s : ℕ} (h : precision i ≤ s) (x y : Axis → ℤ) :
    (digitCharacter h).rangeRestrict (record s x) =
      (digitCharacter h).rangeRestrict (record s y) ↔
    (digitCharacter (le_refl (precision i))).rangeRestrict (record (precision i) x) =
      (digitCharacter (le_refl (precision i))).rangeRestrict (record (precision i) y) := by
  rw [← Subtype.val_inj,← Subtype.val_inj (a := (digitCharacter (le_refl (precision i))).rangeRestrict
    (record (precision i) x))]
  exact (row_eq_iff h x y).trans (row_eq_iff le_rfl x y).symm

end FiniteBorsuk.Hurwitz.Lattice

namespace FiniteBorsuk.Hurwitz.Chart.Local.System

open FiniteBorsuk.Hurwitz.Lattice

attribute [local instance] primeFact residueTopology residueDiscrete
  arithmeticBorel digitsMetric

variable (A : System) [MeasurableSpace A.Base] [BorelSpace A.Base]
  {s t : ℕ} {H K : Type} [AddCommGroup H] [AddCommGroup K] [Fintype H] [Fintype K] {D : ℝ}

theorem same_partition_bound (h : t ≤ s) (π : Digits s →+ H) (ρ : Digits t →+ K)
    (hp : Function.Surjective π) (hr : Function.Surjective ρ)
    (he : ∀ x y, π (record s x) = π (record s y) ↔ ρ (record t x) = ρ (record t y))
    (hf : FiberBound (ρ ∘ A.encode t) D) :
    FiberBound (π ∘ A.encode s) D := by
  rw [fiberBound_iff] at hf ⊢
  intro y
  have hc : Fintype.card H = Fintype.card K :=
    equal_partition_card (hp.comp (record_surjective s)) (hr.comp (record_surjective t)) he
  obtain ⟨v,rfl⟩ := hp y
  obtain ⟨a,rfl⟩ := record_surjective s v
  specialize hf (ρ (record t a))
  rw [← A.integral_projection (primesThrough t) t
    (fun x => if (ρ ∘ A.encode t) x = ρ (record t a) then (1:ℝ) else 0)] at hf
  rw [hc,← A.integral_projection (primesThrough s) s
    (fun x => if (π ∘ A.encode s) x = π (record s a) then (1:ℝ) else 0)]
  apply le_trans _ hf
  apply le_of_eq
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,← A.digits_eq]
  obtain ⟨b,hb⟩ := record_surjective s (digits s (A.arithmetic x))
  have ht : record t b = digits t (A.arithmetic x) := digits_nested h hb
  rw [← hb,← ht,he]

def FrameRows (P : ℝ) : Prop :=
  ∀ i, FiberBound ((digitCharacter (le_refl (precision i))).rangeRestrict ∘ A.encode (precision i))
    (P * 3^(frequencies.q i).primeFactors.card * (frequencies.c i:ℝ)^2)

def FrameFull (Q : ℝ) : Prop :=
  ∀ i, FiberBound (reduceHom (le_refl (precision i)) ∘ A.encode (precision i))
    (Q * 3^(frequencies.q i).primeFactors.card * frequencies.q i)

theorem frame_estimates {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hr : A.FrameRows P) (hf : A.FrameFull Q) :
    A.cylinders.UniformBound (2^20*P*Q) := by
  apply A.exact_estimates hp hq
  · intro i s h
    exact A.same_partition_bound h (digitCharacter h).rangeRestrict
      (digitCharacter (le_refl (precision i))).rangeRestrict
      (digitCharacter h).rangeRestrict_surjective
      (digitCharacter (le_refl (precision i))).rangeRestrict_surjective
      (row_partition h) (hr i)
  · intro i s h
    refine A.same_partition_bound h (reduceHom h) (reduceHom (le_refl (precision i)))
      (reduceHom_surjective h) (reduceHom_surjective _) ?_ (hf i)
    intro x y
    change reduce i _ = reduce i _ ↔ reduce i _ = reduce i _
    rw [reduce_record h,reduce_record h,reduce_record le_rfl,reduce_record le_rfl]

end FiniteBorsuk.Hurwitz.Chart.Local.System
