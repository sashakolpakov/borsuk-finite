module

public import FiniteBorsuk.MatrixGrowth

/-!
# The signed translations in the matrix family

Index the rows by a block and a group element. Each generator is a
block sum of translates of the same matrix unit. A sign is the real
bicharacter associated to the chosen binary bilinear form.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Signed

variable {G I : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq I] {k : ℕ}

structure Sign (G : Type) [AddCommGroup G] where
  s : G → G → ℝ
  unit : ∀ v a, s v a * s v a = 1
  add_left : ∀ v w a, s (v+w) a = s v a * s w a
  add_right : ∀ v a b, s v (a+b) = s v a * s v b

def atom (σ : Sign G) (v a x : G) : ℝ :=
  if x = v + a then σ.s v a else 0

def family (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G) (p : G × G) :
    Mat k k := Matrix.of fun x y =>
  if (e x).1 = (e y).1 then
    ∑ v ∈ W (e x).1, atom σ v p.1 (e x).2 * atom σ v p.2 (e y).2
  else 0

def feature (σ : Sign G) (e : Fin k ≃ I × G) (i j : I) (z : G)
    (p : Fin k × Fin k) : ℝ :=
  if (e p.1).1 = i ∧ (e p.2).1 = j then
    atom σ z (e p.2).2 (e p.1).2
  else 0

def shifts (W : I → Finset G) (i j : I) : Finset G :=
  ((W i) ×ˢ (W j)).image (fun p => p.1 + p.2)

def gram (σ : Sign G) (W : I → Finset G) (e : Fin k ≃ I × G) [Fintype I] :
    Tensor k :=
  ∑ i, ∑ j, ∑ v ∈ W i, ∑ w ∈ W j,
    Matrix.vecMulVec (feature σ e i j (v+w)) (feature σ e i j (v+w))

end FiniteBorsuk.MatrixModel.Signed
