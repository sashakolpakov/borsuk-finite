import FiniteBorsuk.HeightPrimes
import FiniteBorsuk.HeightRaster
import FiniteBorsuk.RealSharpThinning

/-!
The allowed lattice points before and after removal of common prime
divisors. The finite residue table is the one used in the grid identity.
-/

noncomputable section
open PointCount Configuration SieveData Prefix
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq

def permitted := Allowed Paper.halfM u v

def population (N : ℕ) : Finset Vector9 :=
  (Sieve.box N 9).toFinset.filter fun x => permitted x ∧ position N x ∈ shell

def residues : Finset Vector9 := (Prefix.select (Prefix.box 0 M) permitted).toFinset

theorem residue_size : residues.card = Paper.halfM^7 :=
  (List.toFinset_card_of_nodup (select_nodup (box_nodup _ _) _)).trans (Paper.allowed_count 0)

theorem has_residue {x : Vector9} (h : permitted x) :
    ∃ a ∈ residues, Cong M x a := by
  have hg := wrap_cong 0 M x
  refine ⟨_,List.mem_toFinset.mpr (mem_select.mpr
    ⟨Prefix.mem_box.mpr (wrap_inside Paper.prefix_modulus_pos 0 x),?_⟩),hg⟩
  exact h.of_cong (by rw [Paper.prefix_double_int]; exact hg.symm)

theorem allowed_prime {x : Vector9} (h : permitted x)
    (p : ℕ) (hp : p.Prime) (d : ∀ i, (p:ℤ) ∣ x i) :
    3000 < p ∧ M.Coprime p := by
  have no : ¬ p ∣ M := by
    intro e
    have a := h.1
    rw [Paper.prefix_double_int] at a
    have b : (p:ℤ) ∣ dot x v := by
      rw [dot,← Fin.sum_univ_def]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (d i) _
    have c := dvd_sub b ((Int.natCast_dvd_natCast.mpr e).trans a)
    rw [sub_sub_cancel] at c
    exact hp.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp
      (show (p:ℤ) ∣ ((1:ℕ):ℤ) from c)))
  refine ⟨?_, (hp.coprime_iff_not_dvd.mpr no).symm⟩
  by_contra! le
  apply no
  rw [modulus]
  exact dvd_pow (small_dvd hp.pos le) (by decide : 32 ≠ 0)

variable {N : ℕ} {x : Vector9}

theorem annulus_of_position (hn : 0 < N) (h : position N x ∈ shell) :
    (N:ℤ)^2 ≤ 4*dot x x ∧ dot x x ≤ (N:ℤ)^2 := by
  have hp : (0:ℝ) < (N:ℝ)^2 := by positivity
  have l : (1/2:ℝ)^2 ≤ ‖position N x‖^2 := by gcongr; exact h.1
  have r : ‖position N x‖^2 ≤ (1:ℝ)^2 := by gcongr; exact h.2
  rw [position_norm,le_div_iff₀ hp] at l
  rw [position_norm,div_le_iff₀ hp,one_pow,one_mul] at r
  have a : (N:ℝ)^2 ≤ 4*(dot x x:ℝ) := by linarith only [l]
  exact ⟨by exact_mod_cast a, by exact_mod_cast r⟩

theorem mem_population (hn : 0 < N) :
    x ∈ population N ↔ permitted x ∧ position N x ∈ shell := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  apply List.mem_toFinset.mpr
  apply Sieve.mem_box.mpr
  intro i
  have hx := (Sieve.coord_square_le x i).trans (annulus_of_position hn h.2).2
  rw [← sq] at hx
  exact abs_le.mp (le_of_sq_le_sq (by rw [sq_abs]; exact hx) (Int.natCast_nonneg N))

theorem population_nz (hn : 0 < N) (hx : x ∈ population N) : x ≠ 0 := by
  intro h
  have hs := ((mem_population hn).mp hx).2.1
  subst x
  have z : position N 0 = 0 := by ext; simp [position]
  rw [z,norm_zero] at hs
  norm_num at hs

theorem primitive_member (hn : 0 < N) (hx : x ∈ RealSharp.primitive (population N)) :
    x ∈ Sieve.universe M N u v := by
  obtain ⟨mem,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨ha,hb⟩ := (mem_population hn).mp mem
  have hc : Sieve.content x ∣ RealSharp.content x := by
    apply Finset.dvd_gcd
    intro i _
    exact Int.ofNat_dvd_left.mp (Sieve.content_dvd x i)
  rw [hp] at hc
  obtain ⟨l,r⟩ := annulus_of_position hn hb
  refine Sieve.mem_universe.mpr ⟨Nat.eq_one_of_dvd_one hc,l,r,?_⟩
  have four : 4 * (Paper.halfM : ℤ) = 2 * M := by
    rw [show (4 : ℤ) = 2 * 2 by decide, mul_assoc, Paper.prefix_double_int]
  unfold permitted Allowed at ha
  rw [four,Paper.prefix_double_int] at ha
  exact ha

theorem sieve_loss (h : M ≤ N) :
    ((population N).card : ℝ) - (Sieve.universe M N u v).length ≤
      (((Paper.halfM^7 : ℕ) : ℝ) / (M:ℝ)^9 * (3^9 / (8*3000^8)) +
      3^9 / (8*(↑(N/M : ℕ) : ℝ)^8)) * (N:ℝ)^9 := by
  have hn := lt_of_lt_of_le Paper.prefix_modulus_pos h
  have sub : RealSharp.primitive (population N) ⊆ (Sieve.universe M N u v).toFinset :=
    fun _ hx => List.mem_toFinset.mpr (primitive_member hn hx)
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  apply le_trans (sub_le_sub_left (Nat.cast_le.mpr bound) _)
  rw [← residue_size]
  refine RealSharp.sieve_loss_nine Paper.prefix_modulus_pos h residues
    (fun _ hx => has_residue ((mem_population hn).mp hx).1) ?_
    (fun _ hx => population_nz hn hx) (fun _ hx => allowed_prime ((mem_population hn).mp hx).1)
  intro y hy i
  have hxy := Sieve.mem_box.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1) i
  omega

end FiniteBorsuk.Height
