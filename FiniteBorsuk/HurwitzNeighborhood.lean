module

public import FiniteBorsuk.HurwitzMass
public import FiniteBorsuk.RealHaar
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Neighborhoods in the parameter space of the quaternionic chart

The finite test with congruent units and divisible middle difference
forces agreement of every coordinate at the prescribed coarser level.
In particular the test remains valid at two, without dropping a bit.
-/

@[expose] public noncomputable section
namespace FiniteBorsuk.Hurwitz.Chart.Local

open MeasureTheory Filter Topology
open FiniteBorsuk.RealTransfer (binaryPrime primesThrough eventually_through)
open scoped Quaternion Classical
attribute [local instance] primeFact

namespace IntegralFrame

variable {p k j : ℕ} [Fact p.Prime] (A : IntegralFrame p)

theorem trunc_near (hk : k ≤ j) (x : A.Fiber j)
    (hx : Near (lowerMap p j k) ((p^k : ℕ) : ZMod (p^j)) (Heis.equiv x)
      (Heis.equiv (1 : A.Fiber j))) : A.trunc hk x = 1 := by
  have hc : Near (cast p hk) ((p^k : ℕ) : ZMod (p^j)) (Heis.equiv x)
      (Heis.equiv (1 : A.Fiber j)) := by
    have aux (i : ℕ) (hi : i ≤ j) (he : i = k)
        (h : Near (cast p hi) ((p^k : ℕ) : ZMod (p^j)) (Heis.equiv x)
          (Heis.equiv (1 : A.Fiber j))) :
        Near (cast p hk) ((p^k : ℕ) : ZMod (p^j)) (Heis.equiv x)
          (Heis.equiv (1 : A.Fiber j)) := by
      subst i
      exact h
    exact aux (min k j) (min_le_right _ _) (min_eq_left hk) hx
  have hd : cast p hk ((p^k : ℕ) : ZMod (p^j)) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero_iff]
  exact (Heis.reduceTo_eq (cast_comp hk A.u) (cast_comp hk A.v) _ _
    (A.hyp j) hd hc).trans (map_one _)

theorem local_basis (U : Set A.compatible) (hU : U ∈ 𝓝 (1 : A.compatible)) :
    ∃ k, ∀ x : A.compatible, A.proj k x = 1 → x ∈ U := by
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨W,hW,hw⟩ := Filter.mem_comap.mp hU
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I,T,hT,hs⟩ := hW
  let k := I.sup id
  refine ⟨k, fun x hx => hw (hs ?_)⟩
  intro i hi
  have hle : i ≤ k := Finset.le_sup (f := id) hi
  have he : x.val i = 1 := by
    have h : x.val k = 1 := hx
    rw [← x.prop i k hle, h, map_one]
  simpa only [he] using (mem_of_mem_nhds (hT i) : (1 : A.Fiber i) ∈ T i)

end IntegralFrame

namespace System

variable (A : System)

abbrev Base := ∀ p : Nat.Primes, (A p).compatible

theorem compact : CompactSpace A.Base := by unfold Base; infer_instance
theorem metrizable : TopologicalSpace.MetrizableSpace A.Base := by
  have hP (p : Nat.Primes) : SecondCountableTopology (A p).compatible := by
    exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have h₁ : SecondCountableTopology A.Base := by unfold Base; infer_instance
  have h₂ : CompactSpace A.Base := A.compact
  have h₃ : T2Space A.Base := by unfold Base; infer_instance
  have h₄ : T3Space A.Base := by infer_instance
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _
theorem topological : IsTopologicalGroup A.Base := by unfold Base; infer_instance

def event (S : Finset Nat.Primes) (j : ℕ) : Set A.Base :=
  {x | ∀ p : S, Heis.incidence ((A p.val).proj j (x p.val))}

theorem event_closed (S : Finset Nat.Primes) (j : ℕ) : IsClosed (A.event S j) := by
  simp only [event, Set.ofPred_forall]
  apply isClosed_iInter
  intro p
  have h : IsClosed {x : (A p.val).Fiber j | Heis.incidence x} :=
    isClosed_discrete _
  exact h.preimage (((A p.val).proj_continuous j).comp (continuous_apply p.val))

theorem cylinder {U : Set A.Base} (hU : IsOpen U) (h0 : 1 ∈ U) :
    ∃ (K : Finset Nat.Primes) (k : Nat.Primes → ℕ), binaryPrime ∈ K ∧
      (∀ p, p ∉ K → k p = 0) ∧
      (∀ x : A.Base, (∀ p ∈ K, (A p).proj (k p) (x p) = 1) → x ∈ U) := by
  have hm := hU.mem_nhds h0
  rw [nhds_pi, Filter.mem_pi'] at hm
  obtain ⟨I,T,hT,hsub⟩ := hm
  choose a ha using fun p => (A p).local_basis (T p) (hT p)
  let K := insert binaryPrime I
  let k (p : Nat.Primes) := if p ∈ K then a p else 0
  refine ⟨K,k,Finset.mem_insert_self _ _,fun p hp => by simp [k,hp],?_⟩
  intro x hx
  apply hsub
  intro p hp
  have hp' : p ∈ K := Finset.mem_insert_of_mem hp
  have he := hx p hp'
  rw [show k p = a p from ite_eq_left hp'] at he
  exact ha p (x p) he


def projection (S : Finset Nat.Primes) (j : ℕ) : A.Base →* A.Residues S j where
  toFun x p := (A p.val).proj j (x p.val)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onto (S : Finset Nat.Primes) (j : ℕ) :
    Function.Surjective (A.projection S j) := by
  intro y
  choose z hz using fun p : S => (A p.val).proj_surjective j (y p)
  refine ⟨fun p => if h : p ∈ S then z ⟨p,h⟩ else 1, ?_⟩
  funext p
  change (A p.val).proj j (if h : p.val ∈ S then z ⟨p.val,h⟩ else 1) = y p
  rw [dite_eq_left p.prop]
  exact hz p

theorem good_event {S : Finset Nat.Primes} {j : ℕ} {k : Nat.Primes → ℕ}
    (x : A.Base) (hx : A.good S j k (A.projection S j x)) : x ∈ A.event S j := by
  intro p
  have h := ((Heis.near_iff ((A p.val).hyp j) _ _ _ _).mp (hx p)).2.2
  rw [inv_one, mul_one] at h
  exact h

theorem good_one {S : Finset Nat.Primes} {j : ℕ} {k : Nat.Primes → ℕ}
    (x : A.Base) (hx : A.good S j k (A.projection S j x)) (p : Nat.Primes)
    (hp : p ∈ S) (hkj : k p ≤ j) : (A p).proj (k p) (x p) = 1 := by
  change (x p).val (k p) = 1
  rw [← (x p).prop _ _ hkj]
  exact (A p).trunc_near hkj _ (hx ⟨p,hp⟩)


section Haar

variable [MeasurableSpace A.Base] [BorelSpace A.Base]

def law : Measure A.Base := by
  have := A.compact
  exact Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance law_probability : IsProbabilityMeasure A.law where
  measure_univ := by
    unfold law
    exact Measure.haarMeasure_self

instance law_haar : A.law.IsHaarMeasure := by
  unfold law
  infer_instance

open scoped NNReal

def weight (S : Finset Nat.Primes) (j : ℕ) : ℝ≥0 := ∏ p ∈ S, ((p.val^j : ℕ) : ℝ≥0)^4

def incidence (S : Finset Nat.Primes) (j : ℕ) : Measure A.Base :=
  weight S j • A.law.restrict (A.event S j)

instance finite_incidence (S : Finset Nat.Primes) (j : ℕ) :
    IsFiniteMeasure (A.incidence S j) := by
  unfold incidence
  infer_instance

theorem product_le_mass (S : Finset Nat.Primes) (j : ℕ) (k : Nat.Primes → ℕ)
    {U : Set A.Base} (hU : IsOpen U)
    (hsub : ∀ x, A.good S j k (A.projection S j x) → x ∈ U) :
    (∏ p ∈ S, (A p).nearMass j (k p)) ≤ (A.incidence S j).real U := by
  have hm := measure_lower_of_quotient A.law (A.projection S j) (A.onto S j)
    (hU.measurableSet.inter (A.event_closed S j).measurableSet)
    (A.good S j k) (fun x hx => ⟨hsub x hx, A.good_event x hx⟩)
  have hp : 0 < (Fintype.card (A.Residues S j) : ℝ) := by positivity
  rw [A.prod_weight S j k, incidence, measureReal_nnreal_smul_apply,
    measureReal_restrict_apply hU.measurableSet, weight, NNReal.coe_prod, mul_div_assoc]
  simp only [NNReal.coe_pow, NNReal.coe_natCast]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  rw [div_le_iff₀ hp, mul_comm]
  exact hm

def η (j : ℕ) : Measure A.Base := A.incidence (primesThrough j) j

instance finite_η (j : ℕ) : IsFiniteMeasure (A.η j) := by
  unfold η
  infer_instance

/-- The neighborhood lower bound required by the compact group slice theorem. -/
theorem neighborhood_mass (U : Set A.Base) (hU : IsOpen U) (h0 : 1 ∈ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c ≤ (A.η j).real U := by
  obtain ⟨K,k,h2,hk,he⟩ := A.cylinder hU h0
  obtain ⟨c,hc,hw⟩ := uniform_near_mass A K h2 k hk
  refine ⟨c,hc,?_⟩
  have hprec : ∀ᶠ j in atTop, ∀ p ∈ K, k p ≤ j :=
    K.eventually_all.mpr (fun p _ => eventually_ge_atTop (k p))
  filter_upwards [eventually_through K, hprec, eventually_gt_atTop 0] with j hK hj hpos
  apply (hw j hpos hj _ hK).trans
  apply A.product_le_mass _ _ _ hU
  exact fun x hx => he x fun p hp => A.good_one x hx p (hK hp) (hj p hp)

end Haar

end System
end FiniteBorsuk.Hurwitz.Chart.Local
