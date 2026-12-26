module

public import FiniteBorsuk.MatrixShift

/-!
# Doubles in the finite coordinate box

Every double is in the image of (Z,W) ↦ (Z+W,Z−W). The cost
of restricting to these increments is independent of the modulus.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Shift

open Pivot
open scoped Classical

variable {k b n : ℕ} [NeZero n]

def good (i : Columns (b+b) k n) : Prop :=
  ∃ j : Columns (b+b) k n, ∀ a c, i a c = 2 * j a c

end FiniteBorsuk.MatrixModel.Split.Shift
