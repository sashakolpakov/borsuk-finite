module

public import FiniteBorsuk.BicliqueLines
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! Ten-tuples of distinct lines: decomposition by their unique span,
a summable majorant, and the limit for each fixed span. -/

@[expose] public noncomputable section

open Set Module Submodule Filter
open scoped Classical Topology

namespace Biclique

theorem card_partition {α β : Type} (A : Finset α) (F : β → Finset α)
    (sub : ∀ b, F b ⊆ A) (part : ∀ x ∈ A, ∃! b, x ∈ F b) :
    HasSum (fun b => ((F b).card:ℝ)) (A.card:ℝ) := by
  let f (x : α) (b : β) : ℝ := if x ∈ F b then 1 else 0
  have h (x : α) (hx : x ∈ A) : HasSum (f x) 1 := by
    obtain ⟨b,hb,unique⟩ := part x hx
    have he (a : β) : x ∈ F a ↔ a = b := ⟨unique _,by rintro rfl; exact hb⟩
    simpa only [f,he] using! hasSum_ite_eq b (1:ℝ)
  have hc (b : β) : ∑ x ∈ A, f x b = ((F b).card:ℝ) := by
    unfold f
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (sub b)]
    simp
  have hs := hasSum_sum (f := f) (a := fun _ => (1:ℝ)) (s := A) h
  simpa only [hc,Finset.sum_const,nsmul_eq_mul,mul_one] using hs

abbrev Row := Fin 10 → Plane

def carrier (u : Row) := ⨆ i, u i

def tuples (P : Plane) (B : ℝ) : Finset Row :=
  (Fintype.piFinset (fun _ => lines P B)).filter Function.Injective

def spanning (P : Plane) (B : ℝ) : Finset Row :=
  (tuples P B).filter (fun u => carrier u = P)

def stratum (d : ℕ) (B : ℝ) :=
  (tuples ⊤ B).filter (fun u => finrank ℝ (carrier u) = d)

def T (P : Plane) (B : ℝ) := ((spanning P B).card:ℝ)

variable {d : ℕ} {P Q : Plane} {B : ℝ} {u : Row}

@[simp] theorem mem_tuples : u ∈ tuples P B ↔
    (∀ i, u i ∈ lines P B) ∧ Function.Injective u :=
  Finset.mem_filter.trans (and_congr_left' Fintype.mem_piFinset)

theorem mem_spanning : u ∈ spanning P B ↔ u ∈ tuples P B ∧ carrier u = P :=
  Finset.mem_filter

theorem mem_stratum : u ∈ stratum d B ↔
    u ∈ tuples ⊤ B ∧ finrank ℝ (carrier u) = d := Finset.mem_filter

theorem T_nonneg (P : Plane) (B : ℝ) : 0 ≤ T P B := Nat.cast_nonneg _

theorem tuples_mono (h : P ≤ Q) (B : ℝ) : tuples P B ⊆ tuples Q B :=
  fun _ hx => mem_tuples.mpr ⟨fun i => lines_mono h B ((mem_tuples.mp hx).1 i),
    (mem_tuples.mp hx).2⟩

theorem carrier_le (h : u ∈ tuples P B) : carrier u ≤ P :=
  iSup_le fun i => (mem_lines.mp ((mem_tuples.mp h).1 i)).2.1

theorem in_carrier (h : u ∈ tuples P B) : u ∈ spanning (carrier u) B := by
  refine mem_spanning.mpr ⟨mem_tuples.mpr ⟨?_,(mem_tuples.mp h).2⟩,rfl⟩
  intro i
  obtain ⟨hr,_,hh⟩ := mem_lines.mp ((mem_tuples.mp h).1 i)
  exact mem_lines.mpr ⟨hr,le_iSup u i,hh⟩

theorem rep_carrier (h : u ∈ tuples P B) : span ℝ (Set.range (rep ∘ u)) = carrier u := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (le_iSup u i : u i ≤ carrier u) (mem_lines.mp ((mem_tuples.mp h).1 i)).1.spec.2.1
  · apply iSup_le
    intro i
    have hr := (mem_lines.mp ((mem_tuples.mp h).1 i)).1
    rw [← hr.spans]
    exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i,rfl⟩)

theorem rational_carrier (h : u ∈ tuples P B) : Rational (carrier u) := by
  rw [← rep_carrier h]
  apply rational_span
  rintro _ ⟨i,rfl⟩
  exact (mem_lines.mp ((mem_tuples.mp h).1 i)).1.spec.1

theorem rank_lower (h : u ∈ tuples P B) : 2 ≤ finrank ℝ (carrier u) := by
  have dim (i) : finrank ℝ (u i) = 1 := (mem_lines.mp ((mem_tuples.mp h).1 i)).1.2
  by_contra! ht
  have eq (i) : u i = carrier u := Submodule.eq_of_le_of_finrank_le
    (le_iSup u i) (by rw [dim]; omega)
  exact (show (0:Fin 10) ≠ 1 by decide) ((mem_tuples.mp h).2 ((eq 0).trans (eq 1).symm))

theorem stratum_sum (d : ℕ) (B : ℝ) :
    HasSum (fun P : Planes d => T P.val B) ((stratum d B).card:ℝ) := by
  apply card_partition _ (fun P : Planes d => spanning P.val B)
  · intro P u hu
    obtain ⟨hs,eq⟩ := mem_spanning.mp hu
    exact mem_stratum.mpr ⟨tuples_mono le_top _ hs,eq ▸ P.property.2⟩
  · intro u hu
    obtain ⟨hs,hd⟩ := mem_stratum.mp hu
    exact ⟨⟨carrier u,rational_carrier hs,hd⟩,in_carrier hs,
      fun Q hQ => Subtype.ext (mem_spanning.mp hQ).2.symm⟩

theorem tuples_card (P : Plane) (B : ℝ) :
    (tuples P B).card = (lines P B).card.descFactorial 10 := by
  let e : (Fin 10 ↪ lines P B) ≃ tuples P B := {
    toFun f := ⟨fun i => f i,mem_tuples.mpr ⟨fun i => (f i).property,
      fun _ _ h => f.injective (Subtype.ext h)⟩⟩
    invFun u := ⟨fun i => ⟨u.val i,(mem_tuples.mp u.property).1 i⟩,
      fun _ _ h => (mem_tuples.mp u.property).2 (congrArg Subtype.val h)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using (Fintype.card_congr e).symm

theorem tuples_density (hd : 2 ≤ d) (hr : Rational P) (rank : finrank ℝ P = d) :
    Tendsto (fun B : ℝ => ((tuples P B).card:ℝ)/B^(d*10)) atTop
      (𝓝 ((coeffLine d / D P)^10)) := by
  have lim := line_density hd hr rank
  have small (i : ℕ) :
      Tendsto (fun B : ℝ => (((lines P B).card - i : ℕ):ℝ)/B^d)
        atTop (𝓝 (coeffLine d / D P)) := by
    have hi : Tendsto (fun B : ℝ => (i:ℝ)/B^d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    have hl := lim.sub hi
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl lim
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sub_le_iff_le_add.mpr (by exact_mod_cast (show
        (lines P B).card ≤ (lines P B).card - i + i by omega))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
  have h := tendsto_finsetProd (f := fun i (B : ℝ) => (((lines P B).card - i : ℕ):ℝ)/B^d)
    (a := fun _ => coeffLine d / D P) (Finset.range 10) (fun i _ => small i)
  simpa only [tuples_card,Nat.descFactorial_eq_prod_range,Nat.cast_prod,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,pow_mul,div_pow] using h

end Biclique

end

/-! Uniform bounds on the complete count in each rank. -/

@[expose] public noncomputable section

open Set Module Submodule Filter
open scoped Classical Topology

namespace Biclique

variable {d : ℕ} {B : ℝ}

/-- Majorant for the ten-tuple count divided by the growth power. -/
def payment (P : Planes d) : ℝ := (4^10:ℝ)^d * cost P

theorem payment_nonneg (P : Planes d) : 0 ≤ payment P :=
  mul_nonneg (by positivity) (cost_nonneg _)

theorem payment_summable : Summable (payment (d := d)) :=
  cost_summable.mul_left _

theorem payment_total : ∑' P : Planes d, payment P ≤ ((2:ℝ)^42)^d := by
  unfold payment
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left cost_bound (show 0 ≤ (4^10:ℝ)^d by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

theorem all_short (P : Planes d) (ht : (spanning P.val B).Nonempty) :
    short (basisSet P) B = basisSet P := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨h,eq⟩ := mem_spanning.mp hu
  obtain ⟨hs,hsp⟩ := basisSet_spec P
  let q := short (basisSet P) B
  have sub : P.val ≤ span ℝ (q : Set E) := by
    have hh : span ℝ (Set.range (rep ∘ u)) ≤ span ℝ (q : Set E) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨hr,le,hh⟩ := mem_lines.mp ((mem_tuples.mp h).1 i)
      have hl : (short (basisSet P) ‖rep (u i)‖ : Set E) ⊆ q := by
        intro v hv
        exact mem_short.mpr ⟨(mem_short.mp hv).1,(mem_short.mp hv).2.trans hh⟩
      apply span_mono hl
      exact hs.minimal _ hr.spec.1 (by rw [hsp]; exact le hr.spec.2.1)
    rwa [rep_carrier h,eq] at hh
  apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
  refine ((basisSet_card P).trans P.property.2.symm).le.trans ?_
  exact (finrank_mono sub).trans (by simpa [q,short] using finrank_span_le_card (R := ℝ) (q : Set E))

theorem T_bound (P : Planes d) (hB : 0 ≤ B) : T P.val B ≤ payment P * B^(d*10) := by
  rcases (spanning P.val B).eq_empty_or_nonempty with he | ht
  · rw [T,he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (payment_nonneg _) (by positivity)
  have bound : (spanning P.val B).card ≤ (points P.val B).card ^ 10 := by
    have hline : (lines P.val B).card ≤ (points P.val B).card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.erase_subset _ _))
    refine (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left hline 10
  have h : Cluster P.val (points P.val B) (2*B) := by
    refine ⟨fun x hx => (mem_points.mp hx).1, fun x hx => (mem_points.mp hx).2.2,?_⟩
    intro x hx y hy
    exact (norm_sub_le x y).trans ((add_le_add (mem_points.mp hx).2.1
      (mem_points.mp hy).2.1).trans_eq (two_mul B).symm)
  obtain ⟨h₁,h₂⟩ := basisSet_spec P
  have hc := packing h₁ h₂ (by positivity) h
  refine le_trans (show T P.val B ≤ ((points P.val B).card:ℝ)^10 by
    unfold T; exact_mod_cast bound) ?_
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 10).trans_eq ?_
  have he : pack (basisSet P) (2*B) =
      ∏ v ∈ basisSet P, (4*B)*‖v‖⁻¹ := by
    apply Finset.prod_congr rfl
    intro v hv
    have hl := (mem_short.mp (show v ∈ short (basisSet P) B by rwa [all_short P ht])).2
    have hn := norm_pos_iff.mpr (h₁.good v hv).2.2
    rw [max_eq_right ((one_le_div hn).mpr (by linarith)),div_eq_mul_inv]
    ring
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,basisSet_card,mul_pow,
    ← Finset.prod_pow,payment,cost]
  simp only [weight, inv_pow, mul_pow, pow_mul]
  rw [show ((4:ℝ)^d)^10 = ((4:ℝ)^10)^d by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
  ring

theorem rank_count (d : ℕ) (hB : 0 ≤ B) :
    ((stratum d B).card:ℝ) ≤ ((2:ℝ)^42)^d * B^(d*10) := by
  have h := (stratum_sum d B)
  have hs := (payment_summable (d:=d)).mul_right (B^(d*10))
  rw [← h.tsum_eq]
  refine (h.summable.tsum_le_tsum (fun P => T_bound P hB) hs).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right payment_total (by positivity)

end Biclique

end

/-! Counting ordered rational bicliques by the ranks of their two spans. -/

@[expose] public noncomputable section

open Set Module Submodule Filter
open scoped Classical Topology

namespace Biclique

private theorem negligible {k l : ℕ} (hkl : k < l) {A : ℝ} {f : ℝ → ℝ}
    (bounds : ∀ B ≥ 1, 0 ≤ f B ∧ f B ≤ A*B^k) :
    Tendsto (fun B : ℝ => f B/B^l) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℝ => A/B^(l-k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
    exact div_nonneg (bounds B hB).1 (pow_nonneg (zero_le_one.trans hB) _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
    have h0 := zero_lt_one.trans_le hB
    refine (div_le_div_of_nonneg_right (bounds B hB).2 (pow_nonneg h0.le _)).trans_eq ?_
    have he : B^l = B^k * B^(l-k) := by rw [←pow_add, Nat.add_sub_of_le hkl.le]
    rw [he]
    field_simp

theorem T_density {d : ℕ} {P : Plane} (hd : 2 ≤ d) (hr : Rational P)
    (rank : finrank ℝ P = d) :
    Tendsto (fun B : ℝ => T P B / B^(d*10)) atTop (𝓝 ((coeffLine d / D P)^10)) := by
  have ht := tuples_density hd hr rank
  have deficit : Tendsto (fun B : ℝ =>
      ∑ i ∈ Finset.range d, ((stratum i B).card:ℝ)/B^(d*10)) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum
      (f := fun i (B : ℝ) => ((stratum i B).card:ℝ)/B^(d*10)) (a := fun _ => (0:ℝ))
      (Finset.range d) (fun i hi => negligible (k := i*10) (l := d*10)
        (f := fun B => ((stratum i B).card:ℝ)) (A := ((2:ℝ)^42)^i)
        (by have := Finset.mem_range.mp hi; omega)
        (fun _ h => ⟨Nat.cast_nonneg _,rank_count i (zero_le_one.trans h)⟩))
    simpa using hh
  have hlow := ht.sub deficit
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
    have cover : tuples P B ⊆ spanning P B ∪ (Finset.range d).biUnion (fun i => stratum i B) := by
      intro u hu
      by_cases h : carrier u = P
      · exact Finset.mem_union_left _ (mem_spanning.mpr ⟨hu,h⟩)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨finrank ℝ (carrier u),Finset.mem_range.mpr ?_,mem_stratum.mpr ⟨tuples_mono le_top B hu,rfl⟩⟩)
      exact (finrank_lt_finrank_of_lt (lt_of_le_of_ne (carrier_le hu) h)).trans_eq rank
    have hc := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
    rw [←Finset.sum_div,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add.mpr (by unfold T; exact_mod_cast hc)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)

/-- Perpendicularity only across the two ordered lists. -/
def incident (x y : Row) := ∀ i j, y j ≤ (x i)ᗮ

theorem incident_iff (x y : Row) : incident x y ↔ carrier y ≤ (carrier x)ᗮ := by
  constructor
  · intro h
    apply iSup_le
    intro j
    exact Submodule.IsOrtho.symm (U := carrier x) (V := y j)
      (iSup_le fun i => (Submodule.IsOrtho.symm (U:=y j) (V:=x i) (h i j)))
  · intro h i j
    exact (le_iSup y j).trans (h.trans (orthogonal_le (le_iSup x i)))

def bicliques (B : ℝ) : Finset (Row × Row) :=
  ((tuples ⊤ B) ×ˢ (tuples ⊤ B)).filter (fun z => incident z.1 z.2)

def C (B : ℝ) := ((bicliques B).card:ℝ)

def ranks (z : Row × Row) := (finrank ℝ (carrier z.1),finrank ℝ (carrier z.2))

def allowed := ((Finset.range 8) ×ˢ (Finset.range 8)).filter
  (fun p => 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1+p.2 ≤ 9)

def level (p : ℕ × ℕ) (B : ℝ) := (bicliques B).filter (fun z => ranks z = p)

variable {B : ℝ} {p : ℕ × ℕ} {z : Row × Row}

theorem mem_bicliques : z ∈ bicliques B ↔
    (z.1 ∈ tuples ⊤ B ∧ z.2 ∈ tuples ⊤ B) ∧ incident z.1 z.2 :=
  Finset.mem_filter.trans (and_congr_left' Finset.mem_product)

/-- A line cannot occur in both rows. Thus the definitions impose
distinctness on all twenty entries. -/
theorem across (h : z ∈ bicliques B) (i j : Fin 10) : z.1 i ≠ z.2 j := by
  have hu := mem_bicliques.mp h
  have hr := (mem_lines.mp ((mem_tuples.mp hu.1.1).1 i)).1
  intro he
  have hm : rep (z.1 i) ∈ z.2 j := he ▸ hr.spec.2.1
  have h0 := (z.1 i).inner_right_of_mem_orthogonal hr.spec.2.1 (hu.2 i j hm)
  exact hr.spec.2.2 (inner_self_eq_zero.mp h0)

theorem rank_sum (h : z ∈ bicliques B) : (ranks z).1 + (ranks z).2 ≤ 9 := by
  have hv := finrank_mono ((incident_iff _ _).mp (mem_bicliques.mp h).2)
  have ht := (carrier z.1).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at ht
  exact (Nat.add_le_add_left hv _).trans_eq ht

theorem allowed_ranks (h : z ∈ bicliques B) : ranks z ∈ allowed := by
  have hl : 2 ≤ (ranks z).1 := rank_lower (mem_bicliques.mp h).1.1
  have hr : 2 ≤ (ranks z).2 := rank_lower (mem_bicliques.mp h).1.2
  have hs := rank_sum h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,hl,hr,hs⟩

theorem C_eq (B : ℝ) : C B = ∑ p ∈ allowed, ((level p B).card:ℝ) := by
  unfold C level
  rw [Finset.card_eq_sum_card_fiberwise (f := ranks) (t := allowed)
    (fun _ hz => allowed_ranks hz),Nat.cast_sum]

theorem level_bound (p : ℕ × ℕ) (hB : 0 ≤ B) :
    ((level p B).card:ℝ) ≤ ((2:ℝ)^42)^(p.1+p.2) * B^((p.1+p.2)*10) := by
  have sub : level p B ⊆ stratum p.1 B ×ˢ stratum p.2 B := by
    intro z hz
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hz
    have ht := (mem_bicliques.mp hb).1
    exact Finset.mem_product.mpr ⟨mem_stratum.mpr ⟨ht.1,congrArg Prod.fst he⟩,
      mem_stratum.mpr ⟨ht.2,congrArg Prod.snd he⟩⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card sub)
  rw [Finset.card_product,Nat.cast_mul] at h
  refine h.trans ((mul_le_mul (rank_count p.1 hB) (rank_count p.2 hB)
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
  rw [Nat.add_mul, pow_add,pow_add]
  ring

/-- A uniform bound including all real heights at least one. -/
theorem upper (hB : 1 ≤ B) : C B < (10:ℝ)^400 * B^90 := by
  have h0 := zero_lt_one.trans_le hB
  rw [C_eq]
  calc
    _ ≤ ∑ _ ∈ allowed, ((2:ℝ)^42)^9 * B^90 := by
      refine Finset.sum_le_sum fun p hp => (level_bound p h0.le).trans ?_
      have hd := (Finset.mem_filter.mp hp).2.2.2
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd)
        (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity)
    _ < _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have h : allowed.card ≤ 8*8 := (Finset.card_filter_le _ _).trans_eq (by
        rw [Finset.card_product,Finset.card_range])
      exact (mul_le_mul_of_nonneg_right (show (allowed.card:ℝ) ≤ 8*8 by exact_mod_cast h)
        (by positivity)).trans_lt ((show (8:ℝ)*8 * ((2:ℝ)^42)^9 < (10:ℝ)^125 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by decide)))

theorem level_negligible (h : p.1+p.2 < 9) :
    Tendsto (fun B : ℝ => ((level p B).card:ℝ)/B^90) atTop (𝓝 0) :=
  negligible (k:=(p.1+p.2)*10) (A := ((2:ℝ)^42)^(p.1+p.2)) (by omega)
    (fun B hB => ⟨Nat.cast_nonneg _,level_bound p (zero_le_one.trans hB)⟩)

end Biclique
