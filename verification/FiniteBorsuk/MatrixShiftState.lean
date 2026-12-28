module

public import FiniteBorsuk.MatrixNoise
public import FiniteBorsuk.MatrixShiftChart
public import FiniteBorsuk.MatrixRowLaw

/-!
# A state with one free real row and two free modular blocks

The auxiliary data contain two Haar parameters and a real cube point.
A good increment translates the first Haar parameter, leaving the
noise unchanged. The integral offset for other increments makes the
same modular Gram identity hold on the full source space.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Classical

namespace FiniteBorsuk.MatrixModel.Split

open Pivot Pivot.Mesh
open FiniteBorsuk.RealTransfer.System (residueTopology residueDiscrete)
attribute [local instance] stateMetric stateMeas baseMetric baseMeas residueTopology residueDiscrete

abbrev PairBase (k b ℓ : ℕ) := Base k b × Base k ℓ
abbrev Auxiliary (k b ℓ : ℕ) := PairBase k b ℓ × Mesh.Space k ℓ

def pairLaw (k b ℓ : ℕ) : Measure (PairBase k b ℓ) :=
  (law k b).prod (law k ℓ)

instance pairLaw_probability (k b ℓ : ℕ) : IsProbabilityMeasure (pairLaw k b ℓ) := by
  unfold pairLaw
  infer_instance

def auxiliary (k b ℓ : ℕ) : ProbabilityMeasure (Auxiliary k b ℓ) :=
  ⟨(pairLaw k b ℓ).prod (cubeLaw k ℓ : Measure (Mesh.Space k ℓ)), inferInstance⟩

variable {k b ℓ n : ℕ} [NeZero n]

def shiftFirst (i : Columns (b+b) k n) (p : PairBase k b ℓ) :=
  (p.1 * Shift.move i, p.2)

theorem shiftFirst_preserving (i : Columns (b+b) k n) :
    MeasurePreserving (shiftFirst (ℓ := ℓ) i) (pairLaw k b ℓ) (pairLaw k b ℓ) := by
  let : (law k b).IsMulRightInvariant :=
    ⟨fun g => Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((law k b).map (· * g)) _⟩
  exact (measurePreserving_mul_right (law k b) (Shift.move i)).prod (MeasurePreserving.id _)

namespace Layout

variable (D : Layout k ℓ b) (j : ℕ)

def sample (r : Fin k) (z : Input (Auxiliary k b ℓ) k ℓ (b+b) n) : State k ℓ :=
  put (refresh r (z.1.2,z.2.2))
    (plus (D.noisy j (z.1.1.1 * Shift.move z.2.1) z.1.1.2)
      (integerPoint (Shift.offset D z.2.1)))

theorem sample_measurable (r : Fin k) :
    Measurable (D.sample (n := n) j r) := by
  have hm : Measurable (Shift.move (b := b) (k := k) (n := n)) :=
    measurable_of_countable _
  let T := Input (Auxiliary k b ℓ) k ℓ (b+b) n
  have hp : Measurable (fun z : T =>
      ((z.1.1.1 * Shift.move z.2.1), z.1.1.2)) :=
    (measurable_fst.fst.fst.mul (hm.comp measurable_snd.fst)).prodMk measurable_fst.fst.snd
  let H : Columns (b+b) k n → ↥(coherent k ℓ) := fun i => integerPoint (Shift.offset D i)
  let : MeasurableSpace ↥(coherent k ℓ) := borel _
  have : BorelSpace ↥(coherent k ℓ) := ⟨rfl⟩
  have hH : Measurable H := measurable_of_countable _
  have hn := (D.continuous_noisy j).measurable.comp hp
  exact continuous_put.measurable.comp
    (((refresh_measurable ℓ r).comp (measurable_fst.snd.prodMk measurable_snd.snd)).prodMk
      (continuous_plus.measurable.comp (hn.prodMk (hH.comp measurable_snd.fst))))

theorem sample_good (r : Fin k) (a : Auxiliary k b ℓ) (i : Columns (b+b) k n)
    (hi : Shift.good i) (x : Row ℓ) :
    D.sample j r (a,i,x) = put (refresh r (a.2,x))
      (D.noisy j (a.1.1 * Shift.move i) a.1.2) := by
  simp only [sample, Shift.offset_good D i hi]
  apply congrArg (put _)
  apply Subtype.ext
  funext s e
  simp [plus, integerPoint, record]

theorem sample_row (r : Fin k) (a : Auxiliary k b ℓ) (i : Columns (b+b) k n)
    (x : Row ℓ) (hx : x ∈ rowBox ℓ) :
    realMatrix (D.sample j r (a,i,x)) = replaceRow (clipMatrix a.2) r x := by
  rw [← refresh_matrix r a.2 x hx]
  apply congrArg Coding.matrix
  funext e
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num)
    (abs_le.mp (refresh_bound r (a.2,x) e)))

def residual (j n : ℕ) [NeZero n] (u : Base k ℓ) :=
  Mesh.reduce n ((noise j u).val n)

theorem sample_reduce (r : Fin k) (a : Auxiliary k b ℓ) (i : Columns (b+b) k n) (x : Row ℓ) :
    Mesh.reduce n ((D.sample j r (a,i,x)).2.val n) =
      Shift.output D a.1.1 (residual j n a.1.2) i := by
  ext p t
  simp only [sample, put, Shift.output, residual, Mesh.reduce, Matrix.of_apply,
    noisy, reading, plus, Pi.add_apply, integerPoint, Matrix.add_apply, map_add]

end Layout
end FiniteBorsuk.MatrixModel.Split
