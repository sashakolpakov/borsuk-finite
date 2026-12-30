import FiniteBorsuk.HeightArcLift

/-!
All lifted labels are counted exactly. A fixed allowed residue has
one compatible noise at each compatible seven-tuple, and the number
of compatible seven-tuples is independent of the residue. In
particular the seven-coordinate norm estimate can be transported to
the uniform law on the actual translated prefix grid.
-/
noncomputable section
namespace FiniteBorsuk.HeightArc
open RealTransfer.Arc PointCount PointCount.Prefix Configuration SieveData
open scoped Classical
attribute [local instance] Sieve.vectorEq

abbrev Noise (L : ℕ) := Fin 9 → Fin (L/M)
abbrev Trial (L : ℕ) := Param × Noise L

def domain (L R : ℕ) := params 0 (L/R) ×ˢ (Finset.univ : Finset (Noise L))

def permitted (L R : ℕ) (o : Param) (a : Vector9) :=
  ((box a L).toFinset).filter (InPrefix M R Paper.prefixChart o)

def output (L R : ℕ) (o : Param) (a : Vector9) (P : Param → Vector9) (i : Trial L) :=
  wrap a L (plus (P (plus o R i.1)) M (digits i.2))

variable {L R : ℕ} {P : Param → Vector9}

private theorem noise_one (hL : 0 < L) (d : M ∣ L) (a x y : Vector9)
    (hx : Inside a L x) :
    (∑ j : Noise L, if wrap a L (plus y M (digits j)) = x then (1:ℕ) else 0) =
      if Cong M x y then 1 else 0 := by
  have hp := Paper.prefix_modulus_pos
  have hg := grid hp (Nat.div_pos (Nat.le_of_dvd hL d) hp) y x
  have eq : (M:ℤ) * (↑(L/M):ℤ) = L := by rw [← Nat.cast_mul,Nat.mul_div_cancel' d]
  rw [eq] at hg
  have iff (j : Noise L) :
      wrap a L (plus y M (digits j)) = x ↔ Cong L x (plus y M (digits j)) := by
    constructor
    · intro h
      rw [← h]
      exact (wrap_cong _ _ _).symm
    · intro h
      exact (wrap_inside hL _ _).eq hx ((wrap_cong _ _ _).symm.trans h.symm)
  simp only [iff]
  split
  · rename_i yes
    obtain ⟨j,hj,u⟩ := hg.mp yes
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left hj
    · exact fun k _ ne => ite_eq_right (fun h => ne (u k h))
    · simp
  · rename_i no
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro h
    apply no
    apply (h.down (Int.natCast_dvd_natCast.mpr d)).trans
    intro i
    exact ⟨digits j i,by simp [plus]⟩

private theorem mul_class {m : ℕ} (hr : 0 < R) (d : R ∣ m) (o z b : Param) :
    Cong m (plus o R z) (plus o R b) ↔ Cong ((m/R:ℕ):ℤ) z b := by
  have eq (i : Fin 7) : plus o R z i - plus o R b i = (R:ℤ)*(z i-b i) := by
    simp only [plus]
    ring
  have eq' : (m:ℤ) = R*(↑(m/R):ℤ) := by rw [← Nat.cast_mul,Nat.mul_div_cancel' d]
  constructor
  · intro h i
    have ht := h i
    rw [eq,eq'] at ht
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hr.ne') ht
  · intro h i
    rw [eq,eq']
    exact Int.mul_dvd_mul_left _ (h i)

theorem mem_permitted {x a : Vector9} {o : Param} :
    x ∈ permitted L R o a ↔ Inside a L x ∧ InPrefix M R Paper.prefixChart o x := by
  rw [permitted, Finset.mem_filter, List.mem_toFinset,mem_box]

theorem output_mem (hL : 0 < L) (d : M ∣ L)
    (eq : ∀ z, Cong M (P z) (Paper.prefixChart z)) (o : Param) (a : Vector9)
    (i : Trial L) : output L R o a P i ∈ permitted L R o a := by
  refine mem_permitted.mpr ⟨wrap_inside hL _ _,plus o R i.1,?_,?_⟩
  · intro j
    exact ⟨i.1 j,by simp [plus]⟩
  · unfold output
    apply ((wrap_cong _ _ _).symm.down (Int.natCast_dvd_natCast.mpr d)).trans
    apply Cong.trans _ (eq _)
    intro j
    exact ⟨digits i.2 j,by simp [plus]⟩

def multiplicity (L R : ℕ) := ((L/R)/(Paper.halfM/R))^7

private theorem scale_dvd (hr : R ∣ Paper.halfM) (d : M ∣ L) :
    Paper.halfM / R ∣ L/R := by
  have dh : Paper.halfM ∣ L := (show Paper.halfM ∣ M from
    ⟨2,by rw [mul_comm, Paper.prefix_double]⟩).trans d
  obtain ⟨n,hn⟩ := dh
  rw [hn,Nat.mul_div_right_comm hr]
  exact dvd_mul_right _ _

theorem output_card (hL : 0 < L) (d : M ∣ L) (hr : R ∣ Paper.halfM)
    (eq : ∀ z, Cong M (P z) (Paper.prefixChart z)) (o : Param) (a x : Vector9)
    (hx : x ∈ permitted L R o a) :
    ((domain L R).filter fun i => output L R o a P i = x).card = multiplicity L R := by
  obtain ⟨hx',b,hb,hc⟩ := mem_permitted.mp hx
  have hH : 0 < Paper.halfM := by
    apply Nat.pos_of_mul_pos_left (a:=2)
    rw [Paper.prefix_double]
    exact Paper.prefix_modulus_pos
  have hp := Nat.pos_of_dvd_of_pos hr hH
  obtain ⟨b,rfl⟩ := hb.repr
  have iff (z : Param) : Cong M x (P (plus o R z)) ↔ Cong ((Paper.halfM/R:ℕ):ℤ) z b := by
    rw [← mul_class hp hr o,← Paper.prefix_collision]
    exact ⟨fun h => ((eq _).symm.trans h.symm).trans hc,
      fun h => (hc.trans h.symm).trans (eq _).symm⟩
  have dl : R ∣ L := hr.trans ((show Paper.halfM ∣ M from
    ⟨2,by rw [mul_comm, Paper.prefix_double]⟩).trans d)
  have ct := class_card (Nat.div_pos (Nat.le_of_dvd hH hr) hp)
    (Nat.div_pos (Nat.le_of_dvd hL dl) hp) (scale_dvd hr d) 0 b
  rw [multiplicity,← ct, Finset.card_filter,domain,Finset.sum_product, Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (noise_one hL d a x (P (plus o R z)) hx').trans (by rw [iff])

theorem multiplicity_pos (hL : 0 < L) (d : M ∣ L) (hr : R ∣ Paper.halfM) :
    0 < multiplicity L R := by
  have dh : Paper.halfM ∣ L := (show Paper.halfM ∣ M from
    ⟨2,by rw [mul_comm, Paper.prefix_double]⟩).trans d
  have dl := hr.trans dh
  have hH := Nat.pos_of_dvd_of_pos dh hL
  have hR := Nat.pos_of_dvd_of_pos dl hL
  have h1 := Nat.div_pos (Nat.le_of_dvd hL dl) hR
  have h2 := Nat.div_pos (Nat.le_of_dvd hH hr) hR
  exact pow_pos (Nat.div_pos (Nat.le_of_dvd h1 (scale_dvd hr d)) h2) _

theorem output_sum {α : Type*} [AddCommMonoid α] (hL : 0 < L) (d : M ∣ L)
    (hr : R ∣ Paper.halfM) (eq : ∀ z, Cong M (P z) (Paper.prefixChart z))
    (o : Param) (a : Vector9) (f : Vector9 → α) :
    (∑ i ∈ domain L R, f (output L R o a P i)) =
      multiplicity L R • ∑ x ∈ permitted L R o a, f x := by
  have maps : ∀ i ∈ domain L R, output L R o a P i ∈ permitted L R o a :=
    fun i _ => output_mem hL d eq o a i
  rw [← Finset.sum_fiberwise_of_maps_to' maps f, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x hx => by
    rw [Finset.sum_const,output_card hL d hr eq o a x hx]

end FiniteBorsuk.HeightArc
