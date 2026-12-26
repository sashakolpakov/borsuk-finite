module

public import FiniteBorsuk.MatrixSplitTower
public import FiniteBorsuk.MatrixSplitFrame
public import FiniteBorsuk.MatrixEncoder
public import Mathlib.Data.Fintype.Sum

/-!
# Coherent readings from the split chart

The layout permutes coordinates into the two halves of the chart.
No inverse modulo 2 is needed. In particular the proof of uniformity
uses invariance of the fibers and does not need injectivity.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split

open MeasureTheory Filter Topology
open scoped ENNReal Classical


open Pivot.Mesh Matrix
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] baseMetric baseMeas residueTopology residueDiscrete
local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩

abbrev Both (k b : ℕ) := Half k b ⊕ Half k b

structure Layout (k ℓ b : ℕ) where
  col : Fin ℓ ≃ Both k b
  form : Frame (Half k b)

variable {k ℓ b i j : ℕ}

def width (k ℓ : ℕ) := ℓ/2 - k

def layout (k ℓ : ℕ) (hd : 8 ∣ ℓ) (hu : 2*k ≤ ℓ) :
    Layout k ℓ (width k ℓ) := by
  let e : Half k (width k ℓ) ≃ Fin (ℓ/2) :=
    finSumFinEquiv.trans (finCongr (by unfold width; omega))
  let p : Both k (width k ℓ) ≃ Fin ℓ :=
    ((Equiv.sumCongr e e).trans finSumFinEquiv).trans (finCongr (by omega))
  refine ⟨p.symm, frame _ ?_⟩
  rw [Fintype.card_congr e, Fintype.card_fin]
  omega

namespace Layout

variable (D : Layout k ℓ b)

def value (j : ℕ) (x : Level k b j) : Digits k ℓ j :=
  fun p => chart x (D.form.H j) p.1 (D.col p.2)

theorem value_eq {x y : Level k b j} (he : D.value j x = D.value j y) :
    chart x (D.form.H j) = chart y (D.form.H j) := by
  ext i a
  obtain ⟨a,rfl⟩ := D.col.surjective a
  exact congrFun he (i,a)

theorem value_trans {x y : Level k b j} (he : D.value j x = D.value j y)
    (z : Level k b j) : D.value j (x*z) = D.value j (y*z) := by
  unfold value
  rw [chart_congr_right z _ (D.form.gram _) (D.value_eq he)]

theorem value_red (h : i ≤ j) (x : Level k b j) (a : Axis k ℓ) :
    red h (D.value j x a) = D.value i (truncate h x) a := by
  have he := chart_map (red h) x (D.form.H j)
  rw [show (D.form.H j).map (red h) = D.form.H i from D.form.compat_matrix h] at he
  exact congrArg (fun M => M a.1 (D.col a.2)) he.symm

def residues (j : ℕ) := Finset.univ.image (D.value j)

theorem nonempty (j : ℕ) : (D.residues j).Nonempty :=
  Finset.univ_nonempty.image _

def encoder {A : Domain k ℓ} (hA : A.residues = D.residues) :
    Encoder A (Base k b) where
  read j x := D.value j (project j x)
  continuous j := (continuous_of_discreteTopology (f := D.value j)).comp (continuous_project j)
  image j t := by
    rw [hA]
    simp only [residues, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := onto j x
      exact ⟨y,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  congruent j x y h z := by
    simp only [map_mul]
    exact D.value_trans h _
  compatible x := by
    intro i j hij a
    exact (D.value_red hij (x.val j) a).trans
      (congrArg (fun u => D.value i u a) (x.prop i j hij))

theorem gram (j : ℕ) (x y : Level k b j) (i i' : Fin k) :
    (∑ a : Fin ℓ, D.value j x (i,a) * D.value j y (i',a)) =
      ((2 : ZMod j.factorial) • C (x*y⁻¹)) i i' := by
  rw [← chart_pair x y _ (D.form.gram j), Matrix.mul_apply]
  exact Equiv.sum_comp D.col (fun a => chart x (D.form.H j) i a * chart y (D.form.H j) i' a)

theorem exists_grid (hk : 0 < k) (hl : 256*k ≤ ℓ) :
    ∃ (R : ℝ) (A : Domain k ℓ), 0 < R ∧ 0 ∉ A.region ∧ A.residues = D.residues ∧
      ∀ x, x ∈ A.region ↔ R • x ∈ Gauss.realBox k ℓ :=
  scaled_domain hk hl D.residues D.nonempty

end Layout

end FiniteBorsuk.MatrixModel.Split
