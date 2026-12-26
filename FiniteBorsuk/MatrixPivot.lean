module

public import FiniteBorsuk.Matrix
public import FiniteBorsuk.Sampling
public import FiniteBorsuk.RealArcs
public import Mathlib.RingTheory.Int.Basic

/-!
# The lattice estimate for a family of matrix pairings

The two pivot rows can be different. Reindexing both sums by the
remaining entries and the distinguished row leaves one scalar pairing
in each column. All other terms have modulus one and split between the
two active rows, even for complex coefficients supported on an arbitrary
subset of the box.
-/

@[expose] public noncomputable section

open Real Matrix
open FiniteBorsuk.RealTransfer

namespace FiniteBorsuk.MatrixModel.Pivot

variable {k ℓ h N : ℕ} {S : Finset ℤ}

abbrev Box (S : Finset ℤ) (k ℓ : ℕ) := Fin k → Fin ℓ → S

def asReal (X : Box S k ℓ) : Mat k ℓ := Matrix.of fun i t => ((X i t : ℤ) : ℝ)

def wave (v : ℝ) : ℂ := Complex.exp ((↑(2 * π * v) : ℂ) * Complex.I)

theorem norm_wave (v : ℝ) : ‖wave v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (a b : ℝ) : wave (a + b) = wave a * wave b := by
  unfold wave
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem wave_dot (u : ℝ) (x y : Fin ℓ → S) :
    wave (u * ∑ t, ((x t : ℤ) : ℝ) * ((y t : ℤ) : ℝ)) = Sampling.phase u x y := by
  unfold wave Sampling.phase
  push_cast
  congr 1
  ring

/-- The normalized sum on two independent copies of the same box. -/
def boxSum (N : ℕ) (u v : Box S k ℓ → ℂ) (T : Mat k k) : ℂ :=
  (∑ X, ∑ Y, u X * v Y * wave (pairing T (asReal X) (asReal Y))) / (N : ℂ) ^ (2 * (k * ℓ))

private def rowsEquiv (S : Finset ℤ) (k ℓ : ℕ) :
    (Fin (k * ℓ) → S) ≃ Box S k ℓ :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl ↥S)).trans (Equiv.curry _ _ _)

private def inject (r : Fin (k + 1)) (a : Fin (k * ℓ) → S) (x : Fin ℓ → S) :
    Box S (k + 1) ℓ :=
  Fin.insertNth (α := fun _ => Fin ℓ → S) r x (rowsEquiv S k ℓ a)

private theorem sum_split (r : Fin (k + 1)) (f : Box S (k + 1) ℓ → ℂ) :
    (∑ X, f X) = ∑ a : Fin (k * ℓ) → S, ∑ x : Fin ℓ → S, f (inject r a x) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin ℓ → S) r).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm, ← (rowsEquiv S k ℓ).sum_comp]
  rfl

private def rowDot (x y : Fin ℓ → S) : ℝ := ∑ t, ((x t : ℤ) : ℝ) * ((y t : ℤ) : ℝ)

private def rowLeft (T : Mat (k+1) (k+1)) (r s : Fin (k+1))
    (b : Fin (k * ℓ) → S) (x : Fin ℓ → S) :=
  ∑ j, T r (s.succAbove j) * rowDot x (rowsEquiv S k ℓ b j)

private def rowRight (T : Mat (k+1) (k+1)) (r s : Fin (k+1))
    (a b : Fin (k * ℓ) → S) (y : Fin ℓ → S) :=
  ∑ i, ∑ j, T (r.succAbove i) j * rowDot (rowsEquiv S k ℓ a i) (inject s b y j)

private theorem pairing_split (T : Mat (k+1) (k+1)) (r s : Fin (k+1))
    (a b : Fin (k * ℓ) → S) (x y : Fin ℓ → S) :
    pairing T (asReal (inject r a x)) (asReal (inject s b y)) =
    T r s * rowDot x y + rowLeft T r s b x + rowRight T r s a b y := by
  rw [pairing_eq, Fin.sum_univ_succAbove _ r, Fin.sum_univ_succAbove _ s]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, asReal, Matrix.of_apply,
    rowLeft, rowRight, rowDot, inject, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private theorem phase_split (T : Mat (k+1) (k+1)) (r s : Fin (k+1))
    (u v : Box S (k+1) ℓ → ℂ) (a b : Fin (k * ℓ) → S) (x y : Fin ℓ → S) :
    u (inject r a x) * v (inject s b y) *
        wave (pairing T (asReal (inject r a x)) (asReal (inject s b y))) =
    (u (inject r a x) * wave (rowLeft T r s b x)) *
      (v (inject s b y) * wave (rowRight T r s a b y)) * Sampling.phase (T r s) x y := by
  rw [pairing_split, wave_add, wave_add, rowDot, wave_dot]
  ring

private theorem boxSum_split (T : Mat (k+1) (k+1)) (r s : Fin (k+1))
    (u v : Box S (k+1) ℓ → ℂ) :
    boxSum N u v T =
    (∑ a, ∑ b, ∑ x, ∑ y,
      (u (inject r a x) * wave (rowLeft T r s b x)) *
      (v (inject s b y) * wave (rowRight T r s a b y)) * Sampling.phase (T r s) x y) /
        (N : ℂ) ^ (2 * (k * ℓ + ℓ)) := by
  unfold boxSum
  rw [Nat.succ_mul k ℓ, sum_split r]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x Y =>
    u (inject r a x) * v Y * wave (pairing T (asReal (inject r a x)) (asReal Y)))]
  rw [sum_split s]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    phase_split T r s u v a b x y

/-- A uniform constant for the squared sum. -/
def bound (k ℓ : ℕ) (R B : ℝ) : ℝ :=
  (2 * R + 1) ^ (4 * ((k - 1) * ℓ)) *
    ((Sampling.sampleConstant R * (2 * R + 1)^2) ^ ℓ * B ^ 4)

theorem bound_nonneg {R : ℝ} (hR : 0 ≤ R) (B : ℝ) : 0 ≤ bound k ℓ R B := by
  unfold bound Sampling.sampleConstant
  positivity

/-- A single large entry in the coefficient matrix controls the full
sum, at the height of any admissible rational approximation to that entry. -/
theorem entry_height {R B β : ℝ} {q : ℕ} {z : ℤ}
    (hR : 0 ≤ R) (hq : 0 < q) (hqN : q ≤ N)
    (hcop : IsCoprime (q : ℤ) z) (T : Mat k k) (r s : Fin k)
    (hθ : T r s = (z : ℝ) / q + β) (hβ : |β| * N * q ≤ 1)
    (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (u v : Box S k ℓ → ℂ) (hu : ∀ X, ‖u X‖ ≤ B) (hv : ∀ Y, ‖v Y‖ ≤ B) :
    Sampling.height N q β ^ ℓ * ‖boxSum N u v T‖ ^ 2 ≤ bound k ℓ R B := by
  cases k with
  | zero => exact Fin.elim0 r
  | succ k =>
    rw [boxSum_split T r s]
    refine Sampling.minor_arc_frozen hR hq hqN hcop hθ hβ hbox (k * ℓ) ℓ
      (fun a b x => u (inject r a x) * wave (rowLeft T r s b x))
      (fun a b y => v (inject s b y) * wave (rowRight T r s a b y)) ?_ ?_
    · intro a b x
      rw [norm_mul, norm_wave, mul_one]
      exact hu _
    · intro a b y
      rw [norm_mul, norm_wave, mul_one]
      exact hv _

def pencil (A : Fin h → Mat k k) (θ : Fin h → ℝ) : Mat k k := ∑ i, θ i • A i

/-- The cleared row-reduced basis in Section 2. -/
def Pivots (A : Fin h → Mat k k) (D : ℕ) : Prop :=
  ∀ i, ∃ r s : Fin k, ∀ j, A j r s = if j = i then (D : ℝ) else 0

variable {A : Fin h → Mat k k} {D : ℕ} {R B : ℝ}

theorem Pivots.entry (hp : Pivots A D) (θ : Fin h → ℝ) (i : Fin h) :
    ∃ r s, pencil A θ r s = D * θ i := by
  obtain ⟨r, s, hs⟩ := hp i
  refine ⟨r, s, ?_⟩
  simp [pencil, Matrix.sum_apply, hs, mul_comm]

/-- The coefficient matrix gives precisely the linear combination
of the original pairings, including when the test matrices are nonsymmetric. -/
theorem pencil_pairing (A : Fin h → Mat k k) (θ : Fin h → ℝ) (X Y : Mat k ℓ) :
    pairing (pencil A θ) X Y = ∑ i, θ i * pairing (A i) X Y := by
  simp only [pairing_eq, pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The arc estimate for the ith coordinate of the matrix pencil.
The scaled displacement t is measured for Dθᵢ. -/
theorem coordinate_height (hp : Pivots A D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (u v : Box S k ℓ → ℂ) (hu : ∀ X, ‖u X‖ ≤ B) (hv : ∀ Y, ‖v Y‖ ≤ B)
    (θ : Fin h → ℝ) (i : Fin h) (r : ℚ) (t : ℝ)
    (he : D * θ i = Arc.point N r t) (harc : Arc.point N r t ∈ Arc.arc N r) :
    ((r.den : ℝ) * (1 + ‖t‖)) ^ ℓ * ‖boxSum N u v (pencil A θ)‖ ^ 2 ≤ bound k ℓ R B := by
  obtain ⟨x, y, hxy⟩ := hp.entry θ i
  let β := Arc.point N r t - (r : ℝ)
  have hβ : pencil A θ x y = (r.num : ℝ) / r.den + β := by
    rw [hxy, he, ← Rat.cast_def]
    exact (add_sub_cancel _ _).symm
  have hcop : IsCoprime (r.den : ℤ) r.num :=
    (Int.isCoprime_iff_nat_coprime.mpr r.reduced).symm
  have e : Sampling.height N r.den β = (r.den : ℝ) * (1 + ‖t‖) := by
    unfold Sampling.height β
    rw [Real.norm_eq_abs, ← Arc.point_dist hN r t]
    ring
  rw [← e]
  exact entry_height hR r.den_pos harc.1 hcop _ x y hβ harc.2 hbox u v hu hv

def maxHeight [NeZero h] (r : Fin h → ℚ) (t : Fin h → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ((r i).den : ℝ) * (1 + ‖t i‖))

/-- The full estimate (height) in Section 5, squared to avoid half-integral powers. -/
theorem max_height [NeZero h] (hp : Pivots A D) (hN : 0 < N)
    (hR : 0 ≤ R) (hbox : ∀ i ∈ S, |(i : ℝ)| ≤ R * N)
    (u v : Box S k ℓ → ℂ) (hu : ∀ X, ‖u X‖ ≤ B) (hv : ∀ Y, ‖v Y‖ ≤ B)
    (θ : Fin h → ℝ) (r : Fin h → ℚ) (t : Fin h → ℝ)
    (he : ∀ i, D * θ i = Arc.point N (r i) (t i))
    (harc : ∀ i, Arc.point N (r i) (t i) ∈ Arc.arc N (r i)) :
    maxHeight r t ^ ℓ * ‖boxSum N u v (pencil A θ)‖ ^ 2 ≤ bound k ℓ R B := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := Fin h)) (fun i => ((r i).den : ℝ) * (1 + ‖t i‖))
  rw [maxHeight, hi]
  exact coordinate_height hp hN hR hbox u v hu hv θ i (r i) (t i) (he i) (harc i)

end FiniteBorsuk.MatrixModel.Pivot
