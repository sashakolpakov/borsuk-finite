import FiniteBorsuk.HeightLocal
import FiniteBorsuk.HeightArcSampling

/-!
For the denominator-q comparison, the grid modulus L is a multiple
of M. An atom is assigned to its unique representative modulo L.
Within a fixed residue, the shifted half-open cubes are disjoint.
-/
noncomputable section
open PointCount SieveData Prefix Configuration Set MeasureTheory
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def sites (L i : ℕ) (t : Tags (J^i)) :=
  HeightArc.permitted L (J^i) (digits t) 0

def residuePart (S : Finset Vector9) (L : ℕ) (a : Vector9) :=
  S.filter (fun v => Prefix.wrap 0 L v = a)

def occupancy (S : Finset Vector9) (L : ℕ) (a : Vector9) :=
  field (residuePart S L a) L N₄₄ 1

variable {i L : ℕ} {t : Tags (J^i)} {v : Vector9}

theorem site_mem (hL : 0 < L) (d : M ∣ L) (h : inClass i v t) :
    wrap 0 L v ∈ sites L i t :=
  HeightArc.mem_permitted.mpr ⟨wrap_inside hL _ _,
    (InPrefix.periodic ((wrap_cong 0 L v).down (Int.natCast_dvd_natCast.mpr d))).mp h⟩

theorem atom_inside {S : Finset Vector9} {a v : Vector9} (hv : v ∈ residuePart S L a) :
    Cong L v a := by
  rw [← (Finset.mem_filter.mp hv).2]
  exact wrap_cong _ _ _

theorem single_hit (hL : 0 < L) (S : Finset Vector9) (a : Vector9) (z : Space) :
    (hits (residuePart S L a) L N₄₄ z).card ≤ 1 := by
  have h := hits_count (m := L) (P := fun v => Cong L v a)
    (S := residuePart S L a) real_height_pos (fun _ hv => atom_inside hv) z
  have e := count_class hL (by decide : 0 < 1) (anchor L N₄₄ z) a
  rw [mul_one,one_pow] at e
  exact h.trans_eq e

theorem occupancy_exact (hL : 0 < L) (S : Finset Vector9) (a : Vector9) (z : Space) :
    occupancy S L a z =
      if ∃ v ∈ S, wrap 0 L v = a ∧ z ∈ centerCube L N₄₄ v then 1 else 0 := by
  let U := hits (residuePart S L a) L N₄₄ z
  have eq : U.Nonempty ↔ ∃ v ∈ S, wrap 0 L v = a ∧ z ∈ centerCube L N₄₄ v := by
    simp only [Finset.Nonempty,U,hits,residuePart,Finset.mem_filter,and_assoc]
  rw [occupancy,field,Nat.cast_one,div_one]
  split
  · rename_i yes
    have he : U.card = 1 := le_antisymm (single_hit hL S a z) (eq.mpr yes).card_pos
    rw [he,Nat.cast_one]
  · rename_i no
    have he : U.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mt eq.mp no))
    rw [he,Nat.cast_zero]

theorem occupancy_volume (S : Finset Vector9) (a : Vector9) :
    (∫ z, occupancy S L a z) = (residuePart S L a).card * ((L:ℝ)/N₄₄)^9 := by
  rw [occupancy,field_mass _ _ real_height_pos,Nat.cast_one,div_one]

theorem total_volume (hL : 0 < L) (d : M ∣ L) {S : Finset Vector9}
    (h : ∀ v ∈ S, inClass i v t) :
    (∑ a ∈ sites L i t, ∫ z, occupancy S L a z) = S.card * ((L:ℝ)/N₄₄)^9 := by
  have sum : S.card = ∑ a ∈ sites L i t, (residuePart S L a).card :=
    Finset.card_eq_sum_card_fiberwise (f := wrap 0 L) fun v hv => site_mem hL d (h v hv)
  simp_rw [occupancy_volume]
  rw [← Finset.sum_mul,← Nat.cast_sum,← sum]

end FiniteBorsuk.Height
