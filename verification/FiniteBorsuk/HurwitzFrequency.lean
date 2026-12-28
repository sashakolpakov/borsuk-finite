module

public import FiniteBorsuk.HurwitzIntegrable

/-!
# All rational frequencies of the quaternionic torus

Take the finite-order elements of ℍ / ℤ⁴ with their discrete measurable
structure. Each has a bounded representative, a reduced Hurwitz pair and
a primitive content decomposition. Both frequency majorants are integrable
on this concrete index set.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz
open scoped Quaternion
open MeasureTheory

abbrev FrequencyTorus := ℍ ⧸ L.toAddSubgroup

def residue := QuotientAddGroup.mk' L.toAddSubgroup

@[ext] structure Frequency where
  val : FrequencyTorus
  finite : 0 < addOrderOf val

instance : MeasurableSpace Frequency := ⊤

instance : MeasurableSingletonClass Frequency := ⟨fun _ => trivial⟩

private lemma fract_sq (x : ℝ) : (x-⌊x⌋)^2 ≤ 1 := by
  change (Int.fract x)^2 ≤ 1
  nlinarith [Int.fract_nonneg x,Int.fract_lt_one x]

theorem bounded_rep (θ : FrequencyTorus) : ∃ x : ℍ, residue x = θ ∧ ‖x‖ ≤ 2 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup θ
  let z : ℍ := ⟨(⌊y.re⌋:ℤ), (⌊y.imI⌋:ℤ), (⌊y.imJ⌋:ℤ), (⌊y.imK⌋:ℤ)⟩
  have hz : z ∈ L := ⟨⌊y.re⌋,⌊y.imI⌋,⌊y.imJ⌋,⌊y.imK⌋,rfl⟩
  refine ⟨y-z,?_,?_⟩
  · have hzero : residue z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hz
    rw [map_sub,hzero,sub_zero]
    rfl
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    simp only [z,Quaternion.re_sub,Quaternion.imI_sub,Quaternion.imJ_sub,Quaternion.imK_sub]
    linarith only [fract_sq y.re,fract_sq y.imI,fract_sq y.imJ,fract_sq y.imK]

theorem Frequency.reduced (θ : Frequency) :
    ∃ a ∈ O, ∃ b ∈ O, a ≠ 0 ∧ Reduced a b ∧ ‖b‖ ≤ 2*‖a‖ ∧ residue (a⁻¹*b) = θ.val := by
  obtain ⟨x,hx,hb⟩ := bounded_rep θ.val
  let q := addOrderOf θ.val
  have hxq : order x = q := congrArg addOrderOf hx
  have hy : (q : ℍ)*x ∈ L := (order_dvd_iff x q).mp hxq.dvd
  have hq : (q : ℍ) ≠ 0 := by
    rw [← Quaternion.coe_natCast, ← Quaternion.coe_zero, Ne, Quaternion.coe_inj]
    exact_mod_cast θ.finite.ne'
  obtain ⟨d,_,hd,a,ha,b,hb',ha₀,he,hf,hr⟩ :=
    reduce_pair (show (q : ℍ) ∈ O from L_le_O ⟨q,0,0,0,by ext <;> simp⟩) (L_le_O hy) hq
  have heq : a*x = b := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc,← he,hf]
  refine ⟨a,ha,b,hb',ha₀,hr,?_,?_⟩
  · rw [← heq,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · rw [← heq,inv_mul_cancel_left₀ ha₀,hx]

theorem exists_frequency_family :
    ∃ F : Family Frequency, (∀ i, Reduced (F.a i) (F.b i)) ∧
      (∀ i, Primitive (F.A i)) ∧ ∀ i, residue ((F.a i)⁻¹ * F.b i) = i.val := by
  choose a ha b hb hn hr hu he using Frequency.reduced
  choose c _ A hA hf hp using fun i => exists_content (ha i) (hn i)
  have hi : Function.Injective (fun i => (a i,b i)) := by
    intro i j hij
    apply Frequency.ext
    rw [← he i, ← he j, show a i = a j from congrArg Prod.fst hij,
      show b i = b j from congrArg Prod.snd hij]
  exact ⟨⟨a,b,c,A,ha,hb,hn,hu,hA,hf,hi⟩,hr,hp,he⟩

def frequencies := exists_frequency_family.choose

theorem frequencies_reduced (i : Frequency) :
    Reduced (frequencies.a i) (frequencies.b i) :=
  exists_frequency_family.choose_spec.1 i

theorem frequencies_primitive (i : Frequency) : Primitive (frequencies.A i) :=
  exists_frequency_family.choose_spec.2.1 i

theorem frequencies_residue (i : Frequency) :
    residue ((frequencies.a i)⁻¹ * frequencies.b i) = i.val :=
  exists_frequency_family.choose_spec.2.2 i

theorem frequencies_order (i : Frequency) : frequencies.q i = addOrderOf i.val :=
  congrArg addOrderOf (frequencies_residue i)

instance : Countable Frequency := by
  have hs := (frequencies.summable_minor (by decide : 5 ≤ 5)).countable_support
  have he : Function.support (fun i => (‖frequencies.a i‖^(2*5))⁻¹) = Set.univ := by
    ext i
    exact iff_of_true (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (frequencies.nonzero i)))) (Set.mem_univ _)
  rw [he] at hs
  exact Set.countable_univ_iff.mp hs

/-- The analytic transfer uses this product measure for both limits. -/
def spectral : Measure (Frequency × Arch) := Measure.count.prod volume

theorem both_integrable {n : ℕ} (hn : 5 ≤ n) (C D : ℝ) :
    Integrable (frequencies.minorArcBound C n) spectral ∧
    Integrable (frequencies.majorant D n) spectral :=
  ⟨frequencies.minor_integrable hn C,frequencies.major_integrable hn D⟩

end FiniteBorsuk.Hurwitz
