import PointCount.PrefixCount

/-!
The number of distinct residues, the size of each prefix, and their
densities on the grids of Section 7. All density identities are cleared
over the natural numbers. The counts omit primitivity and the annulus
unless explicitly stated.
-/

set_option autoImplicit false
namespace PointCount.Prefix
open Configuration

variable {n m R t q : Nat}

theorem count_class_dvd (hr : 0 < R) (hm : 0 < m) (d : R ∣ m) (o x : Vec n) :
    count o m (fun y => Cong R y x) = (m/R)^n := by
  have e := Nat.mul_div_cancel' d
  have pos : 0 < m/R := Nat.pos_of_ne_zero fun z => by rw [z,Nat.mul_zero] at e; omega
  have h := count_class hr pos o x
  rwa [e] at h

/-- A permutation of the seven-dimensional quotient onto the points
of the chart. The residue list in the count can be taken in any translate. -/
theorem count_chart (hm : 0 < m) (hq : 0 < q) (hr : 0 < R) (h : R ∣ q)
    (f : Param → Vector9) (sep : ∀ b c, Cong m (f b) (f c) ↔ Cong q b c)
    (o : Vector9) (b₀ : Param) :
    count o m (fun x => ∃ b : Param, Cong R b b₀ ∧ Cong m x (f b)) = (q/R)^7 := by
  let l := select (box b₀ q) (fun b => Cong R b b₀)
  have len : l.length = (q/R)^7 := count_class_dvd hr hq h _ _
  rw [← len]
  apply count_image hm o l (select_nodup (box_nodup b₀ q) _) f
  · intro b hb c hc eq
    exact (mem_box.mp (mem_select.mp hb).1).eq (mem_box.mp (mem_select.mp hc).1)
      ((sep _ _).mp eq)
  · intro x
    constructor
    · rintro ⟨b,r,e⟩
      have g := wrap_cong b₀ q b
      refine ⟨_,mem_select.mpr ⟨mem_box.mpr (wrap_inside hq b₀ b),?_⟩,e.trans ((sep _ _).mpr g)⟩
      exact (g.symm.down (Int.natCast_dvd_natCast.mpr h)).trans r
    · rintro ⟨b,hb,e⟩
      exact ⟨b,(mem_select.mp hb).2,e⟩

/-- Multiplying the number of old residues by the number of prefix
classes and by the density denominator gives the full grid size. -/
theorem density_identity (hm : 2*q = m) (d : R ∣ q) :
    128 * m^2 * R^7 * (q/R)^7 = m^9 := by
  calc
    _ = m^2 * ((2* (R*(q/R)))^7) := by
      rw [Nat.mul_pow,Nat.mul_pow,show 2^7 = 128 by decide]
      ac_rfl
    _ = _ := by rw [Nat.mul_div_cancel' d,hm,← Nat.pow_add]

theorem grid_density {P : Vec 9 → Prop} (hm : 0 < m) (ht : 0 < t)
    (D : Nat) (periodic : ∀ x y, Cong m x y → (P x ↔ P y))
    (o : Vec 9) (h : D * count o m P = m^9) : D * count o (m*t) P = (m*t)^9 := by
  rw [count_repeat hm ht o o periodic, ← Nat.mul_assoc,h,Nat.mul_pow]

/-- A single arithmetic class in the annulus is obtained by intersecting
the following grid predicate with the height and primitive tests. -/
def InPrefix (m R : Nat) (f : Param → Vector9) (b₀ : Param) (x : Vector9) :=
  ∃ b : Param, Cong R b b₀ ∧ Cong m x (f b)

theorem InPrefix.periodic {f : Param → Vector9} {b₀ : Param} {x y : Vector9}
    (h : Cong m x y) : InPrefix m R f b₀ x ↔ InPrefix m R f b₀ y := by
  exact ⟨fun ⟨b,e,g⟩ => ⟨b,e,h.symm.trans g⟩,fun ⟨b,e,g⟩ => ⟨b,e,h.trans g⟩⟩

theorem InPrefix.unique {f : Param → Vector9}
    (sep : ∀ b c, Cong m (f b) (f c) ↔ Cong q b c) (d : R ∣ q)
    {x : Vector9} {b₀ c₀ : Param} (h : InPrefix m R f b₀ x) (g : InPrefix m R f c₀ x) :
    Cong R b₀ c₀ := by
  obtain ⟨b,e,t⟩ := h
  obtain ⟨c,a,s⟩ := g
  exact e.symm.trans ((((sep _ _).mp (t.symm.trans s)).down (Int.natCast_dvd_natCast.mpr d)).trans a)

theorem prefix_once {f : Param → Vector9}
    (sep : ∀ b c, Cong m (f b) (f c) ↔ Cong q b c) (hr : 0 < R) (d : R ∣ q)
    (o : Param) {x : Vector9} (h : ∃ b, Cong m x (f b)) :
    ∃ b₀ ∈ box o R, InPrefix m R f b₀ x ∧
      ∀ c₀ ∈ box o R, InPrefix m R f c₀ x → c₀ = b₀ := by
  obtain ⟨b,hb⟩ := h
  have g : InPrefix m R f (wrap o R b) x := ⟨b,wrap_cong o _ _,hb⟩
  refine ⟨_,mem_box.mpr (wrap_inside hr _ _),g,?_⟩
  intro c hc e
  exact (mem_box.mp hc).eq (wrap_inside hr _ _) (InPrefix.unique sep d e g)

end PointCount.Prefix

namespace PointCount.Paper
open Configuration Prefix SieveData
variable {i t : Nat}

theorem prefix_pos : 0 < halfM := by decide +kernel

theorem prefix_modulus_pos : 0 < M := by
  have h : 4 ≤ M := SieveData.chart.positive
  exact Nat.lt_of_lt_of_le (by decide) h

theorem J_pos : 0 < J := Nat.lt_of_lt_of_le (by decide) J_lower

theorem scale_dvd_half (hi : i ≤ 16) : J^i ∣ halfM := by
  have dyad : 2 ∣ J := by decide +kernel
  have d : 2 * J^i ∣ 2 * halfM := by
    rw [prefix_double,modulus]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right dyad (J^i))
      (by rw [← Nat.pow_succ']; exact Nat.pow_dvd_pow J (by omega))
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d

/-- Every member of the actual finite sieve lies in just one of the
J^(7i) prefixes, including level 16. -/
theorem sieve_prefix (hi : i ≤ 16) (o : Param) {x : Vector9} (h : x ∈ A) :
    (box o (J^i)).length = (J^i)^7 ∧
    ∃ b₀ ∈ box o (J^i), InPrefix M (J^i) prefixChart b₀ x ∧
      ∀ c₀ ∈ box o (J^i), InPrefix M (J^i) prefixChart c₀ x → c₀ = b₀ :=
  ⟨box_length _ _,prefix_once prefix_collision (Nat.pow_pos J_pos) (scale_dvd_half hi) o
    ((mem_iff_chart x).mp h).2.2.2⟩

theorem parameter_count (hi : i ≤ 16) (o b₀ : Param) :
    Prefix.count o M (fun b => Cong (J^i) b b₀) = (M / J^i)^7 := by
  have d : J^i ∣ M := by rw [modulus]; exact Nat.pow_dvd_pow J (by omega)
  exact count_class_dvd (Nat.pow_pos J_pos) prefix_modulus_pos d o b₀

theorem binary_count (o b : Param) :
    Prefix.count o M (fun a => Cong M (prefixChart a) (prefixChart b)) = 2^7 := by
  rw [count_congr (fun a => prefix_collision a b)]
  have h := count_class prefix_pos (by decide : 0 < 2) o b
  rwa [Nat.mul_comm halfM,prefix_double] at h

/-- Exact number of distinct residues per prefix before imposing the
annulus and primitivity. -/
theorem prefix_count (hi : i ≤ 16) (o : Vector9) (b₀ : Param) :
    Prefix.count o M (InPrefix M (J^i) prefixChart b₀) = (halfM / J^i)^7 :=
  count_chart prefix_modulus_pos prefix_pos (Nat.pow_pos J_pos)
    (scale_dvd_half hi) prefixChart prefix_collision o b₀

theorem allowed_count (o : Vector9) : Prefix.count o M (Allowed halfM u v) = halfM^7 := by
  have h := prefix_count (i := 0) (by decide) o (fun _ => 0)
  rw [Nat.pow_zero,Nat.div_one] at h
  refine Eq.trans (count_congr fun x => ?_) h
  have f := prefix_frame.allowed_iff (x := x) prefix_half_basis
  rw [prefix_double_int] at f
  rw [f]
  exact ⟨fun ⟨b,e⟩ => ⟨b,fun _ => Int.one_dvd _,e⟩, fun ⟨b,_,e⟩ => ⟨b,e⟩⟩

/-- For every ℓ = M t this is exactly ρ_R ℓ⁹ permitted residues. -/
theorem prefix_grid_density (hi : i ≤ 16) (ht : 0 < t) (o : Vector9) (b₀ : Param) :
    128 * M^2 * (J^i)^7 * Prefix.count o (M*t) (InPrefix M (J^i) prefixChart b₀) = (M*t)^9 := by
  apply grid_density prefix_modulus_pos ht _ (fun _ _ h => InPrefix.periodic h)
  rw [prefix_count hi]
  exact density_identity prefix_double (scale_dvd_half hi)

theorem allowed_density (o : Vector9) :
    128 * M^2 * Prefix.count o M (Allowed halfM u v) = M^9 := by
  have h := density_identity prefix_double (scale_dvd_half (i := 0) (by decide))
  rw [Nat.pow_zero,Nat.one_pow,Nat.mul_one,Nat.div_one] at h
  rwa [allowed_count]

theorem noise_lifts (ht : 0 < t) (o : Vector9) (b : Param) :
    Prefix.count o (M*t) (fun x => Cong M x (prefixChart b)) = t^9 :=
  count_class prefix_modulus_pos ht o _

end PointCount.Paper
