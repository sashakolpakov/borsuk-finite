module

public import FiniteBorsuk.MatrixSplitEncoder
public import FiniteBorsuk.MatrixDoubles

/-!
# Translations of the middle block in the split chart

At a positive modulus n we expose b+b columns. If every entry of the
fresh index is a double, lift a preimage and translate the full chart
by a group element. All other indices use an integral offset in the
ambient coordinates. Both operations give the same prescribed change
of the middle block and preserve the sum of the leading blocks.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Shift

open Matrix Pivot Pivot.Mesh
open scoped Classical

local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩
variable {k ℓ b n : ℕ} [NeZero n]

def modN (n : ℕ) [NeZero n] : ZMod n.factorial →+* ZMod n :=
  ZMod.castHom (Nat.dvd_factorial (NeZero.pos n) le_rfl) (ZMod n)

def atN (n : ℕ) [NeZero n] : Base k b →* Point k b (ZMod n) :=
  (Point.map (modN n)).comp (project n)

theorem atN_onto (n : ℕ) [NeZero n] :
    Function.Surjective (atN (k := k) (b := b) n) :=
  (Point.map_surjective (modN n) (ZMod.ringHom_surjective _)).comp (onto n)

def halves (b : ℕ) : (Fin b ⊕ Fin b) ≃ Fin (b+b) := finSumFinEquiv

def plus (Y : Middle k (b+b) n) : Middle k b n :=
  Y.submatrix id (fun j => halves b (.inl j))

def minus (Y : Middle k (b+b) n) : Middle k b n :=
  Y.submatrix id (fun j => halves b (.inr j))

def combine (U V : Middle k b n) : Middle k (b+b) n :=
  (fromCols U V).submatrix id (halves b).symm

def negFrame (D : Layout k ℓ b) (n : ℕ) [NeZero n] :=
  (D.form.H n).map (modN n)

def pack (D : Layout k ℓ b) (A B : ModSq k n) (Y : Middle k (b+b) n) : Middle k ℓ n :=
  (fromCols (fromCols A (plus Y)) (fromCols B (minus Y) * negFrame D n)).submatrix id D.col

def preimage (j : Columns (b+b) k n) : Point k b (ZMod n) :=
  ⟨plus (Matrix.of j)ᵀ + minus (Matrix.of j)ᵀ,
   plus (Matrix.of j)ᵀ - minus (Matrix.of j)ᵀ, 0⟩

def move (i : Columns (b+b) k n) : Base k b :=
  if hi : good i then (atN_onto n (preimage hi.choose)).choose else 1

def offset (D : Layout k ℓ b) (i : Columns (b+b) k n) : Axis k ℓ → ℤ :=
  if good i then 0 else fun a => (pack D 0 0 ((2 : ZMod n) • (Matrix.of i)ᵀ) a.1 a.2).val

theorem offset_good (D : Layout k ℓ b) (i : Columns (b+b) k n) (hi : good i) :
    offset D i = 0 := ite_eq_left hi

def output (D : Layout k ℓ b) (x : Base k b) (w : Middle k ℓ n) (i : Columns (b+b) k n) :
    Middle k ℓ n :=
  Mesh.reduce n (D.value n (project n (x * move i))) + w + Mesh.reduce n (record n (offset D i))

def J (b n : ℕ) : ModSq (b+b) n :=
  (fromBlocks (1 : ModSq b n) 0 0 (-1 : ModSq b n)).submatrix (halves b).symm (halves b).symm

def front (D : Layout k ℓ b) (w : Middle k ℓ n) :=
  w.submatrix id (fun j => D.col.symm (.inl j))

def back (D : Layout k ℓ b) (w : Middle k ℓ n) :=
  -(w.submatrix id (fun j => D.col.symm (.inr j)) * (negFrame D n)ᵀ)

def A (D : Layout k ℓ b) (x : Base k b) (w : Middle k ℓ n) : ModSq k n :=
  1 + C (atN n x) + (front D w).submatrix id Sum.inl

def S (D : Layout k ℓ b) (w : Middle k ℓ n) : ModSq k n :=
  1 + 1 + ((front D w).submatrix id Sum.inl + (back D w).submatrix id Sum.inl)

def phi (g : Point k b (ZMod n)) : Middle k (b+b) n := combine (g.Z + g.W) (g.Z - g.W)

def P (D : Layout k ℓ b) (x : Base k b) (w : Middle k ℓ n) : Middle k (b+b) n :=
  (2 : ZMod n) • phi (atN n x) +
    combine ((front D w).submatrix id Sum.inr) ((back D w).submatrix id Sum.inr)

def L (D : Layout k ℓ b) (x _y : Base k b) (w u : Middle k ℓ n) (i : Columns (b+b) k n) :
    ModSq k n := A D (x * move i) w * (S D u)ᵀ - S D w * (S D u)ᵀ

def R (D : Layout k ℓ b) (_x y : Base k b) (w u : Middle k ℓ n) (i : Columns (b+b) k n) :
    ModSq k n := S D w * (A D (y * move i) u)ᵀ

end FiniteBorsuk.MatrixModel.Split.Shift
