module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Split coordinates for the matrix incidence problem

The central coordinate is an arbitrary square matrix. Its antisymmetric
part enters the chart. Keeping all entries as free parameters gives a
group over every commutative ring and entrywise reduction between rings.
No cancellation of 2 is used, even when comparing chart fibers.
-/

@[expose] public noncomputable section

open Matrix

namespace FiniteBorsuk.MatrixModel.Split

@[ext] structure Point (k b : ℕ) (R : Type*) where
  Z : Matrix (Fin k) (Fin b) R
  W : Matrix (Fin k) (Fin b) R
  T : Matrix (Fin k) (Fin k) R
  deriving DecidableEq

abbrev Half (k b : ℕ) := Fin k ⊕ Fin b

variable {k b : ℕ} {R S : Type*}

namespace Point

def equiv (k b : ℕ) (R : Type*) :
    Point k b R ≃ Matrix (Fin k) (Fin b) R × Matrix (Fin k) (Fin b) R ×
      Matrix (Fin k) (Fin k) R where
  toFun g := (g.Z,g.W,g.T)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype R] : Fintype (Point k b R) := Fintype.ofEquiv _ (equiv k b R).symm

variable [CommRing R]

instance : Mul (Point k b R) where
  mul g h := ⟨g.Z + h.Z,g.W + h.W,g.T + h.T + (4:R) • (h.Z * g.Wᵀ)⟩

instance : One (Point k b R) where
  one := ⟨0,0,0⟩

instance : Inv (Point k b R) where
  inv g := ⟨-g.Z,-g.W,-g.T + (4:R) • (g.Z * g.Wᵀ)⟩

@[simp] lemma mul_Z (g h : Point k b R) : (g*h).Z = g.Z + h.Z := rfl
@[simp] lemma mul_W (g h : Point k b R) : (g*h).W = g.W + h.W := rfl
@[simp] lemma mul_T (g h : Point k b R) :
    (g*h).T = g.T + h.T + (4:R) • (h.Z * g.Wᵀ) := rfl
@[simp] lemma one_Z : (1 : Point k b R).Z = 0 := rfl
@[simp] lemma one_W : (1 : Point k b R).W = 0 := rfl
@[simp] lemma one_T : (1 : Point k b R).T = 0 := rfl
@[simp] lemma inv_Z (g : Point k b R) : g⁻¹.Z = -g.Z := rfl
@[simp] lemma inv_W (g : Point k b R) : g⁻¹.W = -g.W := rfl
@[simp] lemma inv_T (g : Point k b R) :
    g⁻¹.T = -g.T + (4:R) • (g.Z * g.Wᵀ) := rfl

instance : Group (Point k b R) where
  mul_assoc g h y := by
    apply Point.ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [mul_T,mul_Z,mul_W,transpose_add,Matrix.add_mul,Matrix.mul_add,smul_add]
      abel
  one_mul g := by apply Point.ext <;> simp
  mul_one g := by apply Point.ext <;> simp
  inv_mul_cancel g := by
    apply Point.ext
    · simp
    · simp
    · simp only [mul_T,inv_T,inv_W,transpose_neg,Matrix.mul_neg,smul_neg,one_T]
      abel

end Point

variable [CommRing R]

def C (g : Point k b R) := g.T - g.Tᵀ - (4:R) • (g.Z * g.Wᵀ)

def left (g : Point k b R) : Matrix (Fin k) (Half k b) R :=
  fromCols 1 ((2:R) • g.Z)

def right (g : Point k b R) : Matrix (Fin k) (Half k b) R :=
  fromCols (C g) ((2:R) • g.W)

def chart (g : Point k b R) (H : Matrix (Half k b) (Half k b) R) :=
  fromCols (left g + right g) ((left g - right g) * H)

@[simp] theorem C_one : C (1 : Point k b R) = 0 := by simp [C]

theorem C_mul (g h : Point k b R) :
    C (g*h) = C g + C h - (4:R) • (g.W * h.Zᵀ) - (4:R) • (g.Z * h.Wᵀ) := by
  simp only [C,Point.mul_T,Point.mul_Z,Point.mul_W,transpose_add,transpose_smul,
    transpose_mul,transpose_transpose,Matrix.mul_add,Matrix.add_mul,smul_add]
  abel

@[simp] theorem C_inv (g : Point k b R) : C g⁻¹ = (C g)ᵀ := by
  simp only [C,Point.inv_T,Point.inv_Z,Point.inv_W,transpose_add,transpose_smul,
    transpose_mul,transpose_transpose,transpose_sub,transpose_neg,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg]
  abel

theorem C_difference (g h : Point k b R) :
    C (g*h⁻¹) = C g + (C h)ᵀ + (4:R) • (g.W * h.Zᵀ) + (4:R) • (g.Z * h.Wᵀ) := by
  simp [C_mul]

private lemma twice_mul_twice (Z W : Matrix (Fin k) (Fin b) R) :
    ((2:R) • Z) * ((2:R) • W)ᵀ = (4:R) • (Z * Wᵀ) := by
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show (2:R)*2 = 4 by norm_num]

theorem mixed (g h : Point k b R) :
    left g * (right h)ᵀ + right g * (left h)ᵀ = C (g*h⁻¹) := by
  simp only [left,right,transpose_fromCols,fromCols_mul_fromRows,transpose_one,
    Matrix.one_mul,Matrix.mul_one,twice_mul_twice,C_difference]
  abel

/-- Orthogonality of two frames is governed by their group difference. -/
theorem chart_pair (g h : Point k b R) (H : Matrix (Half k b) (Half k b) R)
    (hH : H * Hᵀ = -1) :
    chart g H * (chart h H)ᵀ = (2:R) • C (g*h⁻¹) := by
  rw [chart,chart,transpose_fromCols,fromCols_mul_fromRows,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc H Hᵀ,hH,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,← mixed]
  simp only [transpose_add,transpose_sub,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,two_smul]
  abel

theorem chart_null (g : Point k b R) (H : Matrix (Half k b) (Half k b) R)
    (hH : H * Hᵀ = -1) :
    chart g H * (chart g H)ᵀ = 0 := by
  rw [chart_pair g g H hH,mul_inv_cancel,C_one,smul_zero]

private lemma frame_add (g : Point k b R) :
    left g + right g = fromCols (1 + C g) ((2:R) • g.Z + (2:R) • g.W) := by
  ext i (j | j) <;> rfl

private lemma frame_sub (g : Point k b R) :
    left g - right g = fromCols (1 - C g) ((2:R) • g.Z - (2:R) • g.W) := by
  ext i (j | j) <;> rfl

/-- Equality of frames, retaining all factors of two at even moduli. -/
theorem chart_eq_iff (g h : Point k b R) (H : Matrix (Half k b) (Half k b) R)
    (hH : H * Hᵀ = -1) :
    chart g H = chart h H ↔
      C g = C h ∧ (2:R) • g.Z + (2:R) • g.W = (2:R) • h.Z + (2:R) • h.W ∧
        (2:R) • g.Z - (2:R) • g.W = (2:R) • h.Z - (2:R) • h.W := by
  have cancel (A B : Matrix (Fin k) (Half k b) R) : A * H = B * H ↔ A = B := by
    refine ⟨fun he => ?_,fun he => by rw [he]⟩
    have h := congrArg (fun X => X * Hᵀ) he
    simpa only [Matrix.mul_assoc,hH,Matrix.mul_neg,Matrix.mul_one,neg_inj] using h
  rw [chart,chart,fromCols_ext_iff,cancel,frame_add,frame_add,frame_sub,frame_sub,
    fromCols_ext_iff,fromCols_ext_iff]
  constructor
  · rintro ⟨⟨hC,hp⟩,_,hm⟩
    exact ⟨add_left_cancel hC,hp,hm⟩
  · rintro ⟨hC,hp,hm⟩
    rw [hC,hp,hm]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem chart_eq_four {g h : Point k b R} (H : Matrix (Half k b) (Half k b) R)
    (hH : H * Hᵀ = -1) (he : chart g H = chart h H) :
    (4:R) • g.Z = (4:R) • h.Z ∧ (4:R) • g.W = (4:R) • h.W := by
  obtain ⟨_,hp,hm⟩ := (chart_eq_iff g h H hH).mp he
  have hz (x : Point k b R) : (4:R) • x.Z =
      ((2:R) • x.Z + (2:R) • x.W) + ((2:R) • x.Z - (2:R) • x.W) := by
    rw [show (4:R) = 2+2 by norm_num,add_smul]
    abel
  have hw (x : Point k b R) : (4:R) • x.W =
      ((2:R) • x.Z + (2:R) • x.W) - ((2:R) • x.Z - (2:R) • x.W) := by
    rw [show (4:R) = 2+2 by norm_num,add_smul]
    abel
  rw [hz g,hz h,hw g,hw h,hp,hm]
  exact ⟨rfl,rfl⟩

/-- Right multiplication descends to chart images for every modulus. -/
theorem chart_congr_right {g h : Point k b R} (y : Point k b R)
    (H : Matrix (Half k b) (Half k b) R) (hH : H * Hᵀ = -1)
    (he : chart g H = chart h H) : chart (g*y) H = chart (h*y) H := by
  obtain ⟨hz,hw⟩ := chart_eq_four H hH he
  obtain ⟨hc,hp,hm⟩ := (chart_eq_iff g h H hH).mp he
  apply (chart_eq_iff _ _ H hH).mpr
  refine ⟨?_,?_,?_⟩
  · simp only [C_mul,← Matrix.smul_mul,hz,hw,hc]
  · simp only [Point.mul_Z,Point.mul_W,smul_add]
    rw [add_add_add_comm,hp,add_add_add_comm]
  · simp only [Point.mul_Z,Point.mul_W,smul_add]
    rw [add_sub_add_comm,hm,add_sub_add_comm]

section Reduction

variable [CommRing S]

private lemma smul_map {m n : Type*} (f : R →+* S) (a : R) (M : Matrix m n R) :
    (a • M).map f = f a • M.map f := by
  ext
  simp [smul_eq_mul]

namespace Point

/-- Entrywise reduction is a homomorphism of the split groups. -/
def map (f : R →+* S) : Point k b R →* Point k b S where
  toFun g := ⟨g.Z.map f,g.W.map f,g.T.map f⟩
  map_one' := by apply Point.ext <;> simp
  map_mul' g h := by
    apply Point.ext
    · exact Matrix.map_add f f.map_add _ _
    · exact Matrix.map_add f f.map_add _ _
    · change (g.T + h.T + (4:R) • (h.Z * g.Wᵀ)).map f =
        g.T.map f + h.T.map f + (4:S) • (h.Z.map f * (g.W.map f)ᵀ)
      simp only [map_ofNat,Matrix.map_add f f.map_add,smul_map,Matrix.map_mul,transpose_map]

@[simp] lemma map_Z (f : R →+* S) (g : Point k b R) : (map f g).Z = g.Z.map f := rfl
@[simp] lemma map_W (f : R →+* S) (g : Point k b R) : (map f g).W = g.W.map f := rfl
@[simp] lemma map_T (f : R →+* S) (g : Point k b R) : (map f g).T = g.T.map f := rfl

lemma map_surjective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (map (k := k) (b := b) f) := by
  intro g
  refine ⟨⟨g.Z.map (Function.surjInv hf),g.W.map (Function.surjInv hf),
    g.T.map (Function.surjInv hf)⟩,?_⟩
  apply Point.ext <;> ext <;> exact Function.surjInv_eq hf _

@[simp] lemma map_id (g : Point k b R) : map (RingHom.id R) g = g := by
  apply Point.ext <;> rfl

lemma map_comp {U : Type*} [CommRing U] (f : R →+* S) (p : S →+* U) (g : Point k b R) :
    map p (map f g) = map (p.comp f) g := by
  apply Point.ext <;> rfl

end Point

theorem C_map (f : R →+* S) (g : Point k b R) : C (Point.map f g) = (C g).map f := by
  simp only [map_ofNat,Point.map_T,Point.map_W,Point.map_Z,C,Matrix.map_sub f (map_sub f),smul_map,Matrix.map_mul,transpose_map]

theorem left_map (f : R →+* S) (g : Point k b R) :
    left (Point.map f g) = (left g).map f := by
  simp only [map_ofNat,Point.map_Z,left,fromCols_map,Matrix.map_one f f.map_zero f.map_one,smul_map]

theorem right_map (f : R →+* S) (g : Point k b R) :
    right (Point.map f g) = (right g).map f := by
  simp only [map_ofNat,Point.map_W,right,C_map,fromCols_map,smul_map]

theorem chart_map (f : R →+* S) (g : Point k b R) (H : Matrix (Half k b) (Half k b) R) :
    chart (Point.map f g) (H.map f) = (chart g H).map f := by
  simp only [chart,left_map,right_map,fromCols_map,Matrix.map_add f f.map_add,
    Matrix.map_sub f (map_sub f),Matrix.map_mul]

theorem map_frame (f : R →+* S) (H : Matrix (Half k b) (Half k b) R) (hH : H * Hᵀ = -1) :
    H.map f * (H.map f)ᵀ = -1 := by
  rw [← transpose_map,← Matrix.map_mul,hH,Matrix.map_neg f (map_neg f),
    Matrix.map_one f f.map_zero f.map_one]

end Reduction

end FiniteBorsuk.MatrixModel.Split
