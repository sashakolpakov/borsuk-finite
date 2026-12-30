import PointCount.Paper
import FiniteBorsuk.HeightCoefficientBase

/-!
# The coefficient formula for the size of the height sieve

Use canonical exponents (b,r) in ℕ × ZMod M. In this representation of
ℤ[t,y]/(y^M-1), multiplication adds the two exponents, reducing only the
second one. This permits negative powers of y without any choice of a lift.
The coefficient calculation is independent of the special properties of
the published chart.
-/
noncomputable section
open PointCount Configuration
namespace FiniteBorsuk.HeightCoefficient
attribute [local instance] Sieve.vectorEq

abbrev RingM (M : ℕ) := AddMonoidAlgebra ℤ (ℕ × ZMod M)

def choices (N d : ℕ) (u : ℤ) : Finset ℤ :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)).filter fun a => (d:ℤ) ∣ a ∧ (2:ℤ) ∣ a-u

def vectors (N d : ℕ) (u : Vector9) :=
  Fintype.piFinset fun i => choices N d (u i)

def F (M N : ℕ) (u v : Vector9) (d : ℕ) : RingM M :=
  ∏ i, ∑ a ∈ choices N d (u i),
    AddMonoidAlgebra.single (a.natAbs^2, ((a*v i:ℤ) : ZMod M)) 1

def weight (x : Vector9) := ∑ i, (x i).natAbs^2

def exponents (M N : ℕ) :=
  (Finset.Icc 0 (N^2)).filter fun b => N^2 ≤ 4*b ∧ 2*M ∣ b

private theorem dot_eq (x y : Vector9) :
    dot x y = ∑ i, x i * y i := by
  rw [dot, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem weight_eq (x : Vector9) : (weight x:ℤ) = dot x x := by
  rw [dot_eq,weight,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [sq,← Int.natAbs_mul,Int.natCast_natAbs,abs_of_nonneg (mul_self_nonneg (x i))]

theorem expand (M N : ℕ) (u v : Vector9) (d : ℕ) :
    F M N u v d = ∑ x ∈ vectors N d u,
      AddMonoidAlgebra.single (weight x, (dot x v:ZMod M)) 1 := by
  rw [F,Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddMonoidAlgebra.prod_single,Finset.prod_const_one]
  congr 1
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum,dot_eq,Int.cast_sum]

private def permitted (M N : ℕ) (v x : Vector9) : Prop :=
  weight x ∈ exponents M N ∧ (dot x v:ZMod M) = 1

private instance (M N : ℕ) (v x : Vector9) : Decidable (permitted M N v x) := by
  unfold permitted
  infer_instance

def population (M N : ℕ) (u v : Vector9) :=
  (vectors N 1 u).filter (permitted M N v)

private theorem vectors_iff (N d : ℕ) (u x : Vector9) :
    x ∈ vectors N d u ↔
      (∀ i, -(N:ℤ) ≤ x i ∧ x i ≤ (N:ℤ)) ∧
      (∀ i, (2:ℤ) ∣ x i-u i) ∧ d ∣ Sieve.content x := by
  simp only [vectors,Fintype.mem_piFinset,choices,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · intro h
    refine ⟨fun i => (h i).1, fun i => (h i).2.2, ?_⟩
    choose y hy using (fun i => (h i).2.1)
    have eq : x = (fun i => (d:ℤ) * y i) := funext hy
    rw [eq,Sieve.content_scale,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  rintro ⟨h,k,l⟩ i
  exact ⟨h i, dvd_trans (Int.natCast_dvd_natCast.mpr l) (Sieve.content_dvd x i), k i⟩

theorem mem_population {M N : ℕ} {u v x : Vector9} :
    x ∈ population M N u v ↔
      (∀ i, -(N:ℤ) ≤ x i ∧ x i ≤ (N:ℤ)) ∧
      (N:ℤ)^2 ≤ 4 * dot x x ∧ dot x x ≤ (N:ℤ)^2 ∧
      (M:ℤ) ∣ dot x v - 1 ∧ (∀ i, (2:ℤ) ∣ x i-u i) ∧ (2 * (M:ℤ)) ∣ dot x x := by
  have hz : (dot x v:ZMod M) = 1 ↔ (M:ℤ) ∣ dot x v - 1 := by
    rw [eq_comm,← Int.cast_one,ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [population,Finset.mem_filter,vectors_iff,permitted,hz,exponents,Finset.mem_Icc,
    one_dvd, Nat.zero_le, true_and, and_true,← weight_eq]
  norm_cast
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d,e⟩,f⟩ => ⟨a,d,c,f,b,e⟩,
    fun ⟨a,d,c,f,b,e⟩ => ⟨⟨a,b⟩,⟨c,d,e⟩,f⟩⟩

theorem read_coefficients (M N : ℕ) (u v : Vector9) (d : ℕ) :
    (∑ b ∈ exponents M N, (F M N u v d).coeff (b,1)) =
      ∑ x ∈ population M N u v, if d ∣ Sieve.content x then (1:ℤ) else 0 := by
  rw [expand,← Finset.sum_filter]
  have e : ((population M N u v).filter fun x => d ∣ Sieve.content x) =
      (vectors N d u).filter (permitted M N v) := by
    ext x
    simp only [population,Finset.mem_filter,vectors_iff, one_dvd,and_true]
    exact ⟨fun ⟨⟨⟨h,k⟩,p⟩,l⟩ => ⟨⟨h,k,l⟩,p⟩,fun ⟨⟨h,k,l⟩,p⟩ => ⟨⟨⟨h,k⟩,p⟩,l⟩⟩
  rw [e,Finset.sum_filter]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (dot x v:ZMod M) = 1
  · simp [permitted,h]
  · simp [permitted,h]

private theorem content_range {M N : ℕ} (hn : 0 < N) {u v x : Vector9}
    (hx : x ∈ population M N u v) : 0 < Sieve.content x ∧ Sieve.content x ≤ N := by
  obtain ⟨h,hx',_⟩ := mem_population.mp hx
  have ex : ∃ i, x i ≠ 0 := by
    by_contra! h0
    rw [dot_eq] at hx'
    have hn' : (0:ℤ) < N := by exact_mod_cast hn
    exact (sq_pos_of_pos hn').not_ge (by simpa [h0] using hx')
  obtain ⟨i,hi⟩ := ex
  have hv := Sieve.content_dvd x i
  refine ⟨Nat.pos_of_ne_zero (fun hz => hi (by simpa [hz] using hv)),?_⟩
  have ha := Nat.le_of_dvd (Int.natAbs_pos.mpr hi)
      (Int.natAbs_natCast (Sieve.content x) ▸ Int.natAbs_dvd_natAbs.mpr hv :
        Sieve.content x ∣ (x i).natAbs)
  have := h i
  omega

open ArithmeticFunction in
private theorem moebius_filter (n N : ℕ) (hn : 0 < n) (hu : n ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, if d ∣ n then moebius d else 0) =
      if n = 1 then (1:ℤ) else 0 := by
  have e : ((Finset.Icc 1 N).filter fun d => d ∣ n) = n.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,
      (Nat.le_of_dvd hn h.1).trans hu⟩,h.1⟩⟩
  rw [← Finset.sum_filter,e,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

/-- Möbius inversion of the nine-factor product gives the exact length
of the primitive list, including all annulus and residue restrictions. -/
theorem coefficient_formula (M N : ℕ) (hn : 0 < N) (u v : Vector9) :
    ((Sieve.universe M N u v).length:ℤ) =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d *
        ∑ b ∈ exponents M N, (F M N u v d).coeff (b,1) := by
  have eq : ((population M N u v).filter fun x => Sieve.content x = 1) =
      (Sieve.universe M N u v).toFinset := by
    ext x
    rw [Finset.mem_filter,mem_population,List.mem_toFinset,Sieve.mem_universe]
    exact ⟨fun ⟨h,hp⟩ => ⟨hp,h.2⟩,fun h => ⟨⟨Sieve.coord_bounds h,h.2⟩,h.1⟩⟩
  simp_rw [read_coefficients,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  symm
  refine (Finset.sum_congr rfl (g := fun x => if Sieve.content x = 1 then (1:ℤ) else 0)
    (fun x hx => moebius_filter _ _ (content_range hn hx).1 (content_range hn hx).2)).trans ?_
  rw [← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one,
    List.toFinset_card_of_nodup (Sieve.universe_nodup _ _ _ _)]

/-- Package the coefficient expression before substituting the very
large modulus. This avoids reducing the numeral 1 in its residue ring. -/
def sumFormula (M N : ℕ) (u v : Vector9) :=
  ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.moebius d *
    ∑ b ∈ exponents M N, (F M N u v d).coeff (b,1)

open PointCount.SieveData Selection in
theorem published : (Paper.n:ℤ) = sumFormula M (pow10 4000000) u v :=
  coefficient_formula M (pow10 4000000) (power_pos 4000000) u v

end FiniteBorsuk.HeightCoefficient
