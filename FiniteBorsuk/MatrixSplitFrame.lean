module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Compatible negative orthogonal matrices over factorial residues

At any one modulus, Lagrange's four-square theorem gives an integral
quaternion of norm squared one less than the modulus. Its multiplication
matrix supplies the required four-row block. A subsequence of the finite
solutions stabilizes at every fixed precision, so compatibility requires
no lifting assumption at the prime two.
-/

@[expose] public noncomputable section

open Matrix Filter Topology

namespace FiniteBorsuk.MatrixModel.Split

structure Frame (ι : Type*) [Fintype ι] [DecidableEq ι] where
  H (j : ℕ) : Matrix ι ι (ZMod j.factorial)
  gram (j : ℕ) : H j * (H j)ᵀ = -1
  compat {i j : ℕ} (h : i ≤ j) (a b : ι) :
    ZMod.castHom (Nat.factorial_dvd_factorial h) (ZMod i.factorial) (H j a b) = H i a b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Frame.compat_matrix (F : Frame ι) {i j : ℕ} (h : i ≤ j) :
    (F.H j).map (ZMod.castHom (Nat.factorial_dvd_factorial h) (ZMod i.factorial)) =
      F.H i := Matrix.ext (F.compat h)

private def quat {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

private theorem quat_gram {R : Type*} [CommRing R] {a b c d : R}
    (he : a^2 + b^2 + c^2 + d^2 = -1) :
    quat a b c d * (quat a b c d)ᵀ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quat,mul_apply,Fin.sum_univ_succ,one_apply] <;>
    first | ring1 | (rw [← he]; ring)

private theorem four (j : ℕ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) (ZMod j.factorial), Q * Qᵀ = -1 := by
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares (j.factorial - 1)
  have hn : a^2 + b^2 + c^2 + d^2 + 1 = j.factorial := by
    rw [he,Nat.sub_add_cancel (Nat.factorial_pos j)]
  refine ⟨quat a b c d,quat_gram ?_⟩
  have h := congrArg (fun n : ℕ => (n : ZMod j.factorial)) hn
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.natCast_self] at h
  exact eq_neg_of_add_eq_zero_left h

/-- No compatibility between the individual finite solutions is needed. -/
theorem exists_at (h : 4 ∣ Fintype.card ι) (j : ℕ) :
    ∃ M : Matrix ι ι (ZMod j.factorial), M * Mᵀ = -1 := by
  obtain ⟨m,hm⟩ := h
  let e : ι ≃ Fin 4 × Fin m := Fintype.equivOfCardEq (by simp [hm])
  obtain ⟨Q,hQ⟩ := four j
  let B := blockDiagonal (fun _ : Fin m => Q)
  have hb : B * Bᵀ = -1 := by
    unfold B
    rw [blockDiagonal_transpose,← blockDiagonal_mul]
    simp_rw [hQ]
    change blockDiagonal (-(1 : Fin m → Matrix (Fin 4) (Fin 4) (ZMod j.factorial))) = -1
    rw [blockDiagonal_neg,blockDiagonal_one]
  refine ⟨B.submatrix e e,?_⟩
  change B.submatrix e e * Bᵀ.submatrix e e = -1
  rw [submatrix_mul_equiv,hb]
  exact congrArg Neg.neg (submatrix_one_equiv e)

private theorem reduce_gram {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix ι ι R) (h : M * Mᵀ = -1) : M.map f * (M.map f)ᵀ = -1 := by
  ext i j
  have he := congrArg (fun B => f (B i j)) h
  by_cases hij : i = j <;>
    simpa only [mul_apply,transpose_apply,map_apply,Matrix.neg_apply,one_apply,hij,
      ite_true,ite_false,map_sum,map_mul,map_one,map_zero,map_neg] using he

local instance factorial_neZero (j : ℕ) : NeZero j.factorial := ⟨(Nat.factorial_pos j).ne'⟩

theorem frame_nonempty (h : 4 ∣ Fintype.card ι) : Nonempty (Frame ι) := by
  choose M hM using exists_at h
  let L := fun (n j : ℕ) (a b : ι) => ((M n a b).val : ZMod j.factorial)
  obtain ⟨H,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq L
  have stable (j : ℕ) : ∀ᶠ n in atTop, L (φ n) j = H j :=
    (tendsto_pi_nhds.mp ht j).eventually
      ((isOpen_discrete {H j}).mem_nhds (Set.mem_singleton _))
  refine ⟨⟨fun j => Matrix.of (H j),?_,?_⟩⟩
  · intro j
    obtain ⟨n,hn,hj⟩ := ((stable j).and (hφ.tendsto_atTop.eventually (eventually_ge_atTop j))).exists
    let f := ZMod.castHom (Nat.factorial_dvd_factorial hj) (ZMod j.factorial)
    have he : Matrix.of (H j) = (M (φ n)).map f := by
      rw [← hn]
      ext a b
      change ((M (φ n) a b).val : ZMod j.factorial) = f (M (φ n) a b)
      rw [← map_natCast f,ZMod.natCast_zmod_val]
    rw [he]
    exact reduce_gram f _ (hM _)
  · intro i j hij a b
    obtain ⟨n,hi,hj⟩ := ((stable i).and (stable j)).exists
    rw [← hi,← hj]
    simp only [Matrix.of_apply,L,map_natCast]

def frame (ι : Type*) [Fintype ι] [DecidableEq ι] (h : 4 ∣ Fintype.card ι) : Frame ι :=
  Classical.choice (frame_nonempty h)

end FiniteBorsuk.MatrixModel.Split
