module

public import FiniteBorsuk.MatrixShiftChart

/-!
# The shifted Gram identity on every finite quotient

After undoing the negative orthogonal change of basis, the two leading
blocks have constant sum as the fresh index varies. Their pairing
therefore splits into two one-variable terms. The other columns give
the difference of the two ordinary Gram pairings.
-/

@[expose] public noncomputable section

namespace FiniteBorsuk.MatrixModel.Split.Shift

open Matrix Pivot Pivot.Mesh
open scoped Classical

local instance (j : ℕ) : NeZero j.factorial := ⟨j.factorial_pos.ne'⟩
variable {k ℓ b n : ℕ}

theorem J_unit (b n : ℕ) : IsUnit (J b n) := by
  have he : J b n * J b n = 1 := by
    rw [J, submatrix_mul_equiv, fromBlocks_multiply]
    simp [submatrix_one_equiv]
  exact ⟨⟨J b n,J b n,he,he⟩,rfl⟩

private theorem plus_combine (U V : Middle k b n) : plus (combine U V) = U := by
  ext i j
  change fromCols U V i ((halves b).symm (halves b (.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem minus_combine (U V : Middle k b n) : minus (combine U V) = V := by
  ext i j
  change fromCols U V i ((halves b).symm (halves b (.inr j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem combine_parts (Y : Middle k (b+b) n) :
    combine (plus Y) (minus Y) = Y := by
  ext i j
  obtain ⟨a,rfl⟩ := (halves b).surjective j
  change fromCols (plus Y) (minus Y) i ((halves b).symm (halves b a)) = _
  rw [Equiv.symm_apply_apply]
  cases a <;> rfl

private theorem combine_add (U V P Q : Middle k b n) :
    combine (U+P) (V+Q) = combine U V + combine P Q := by
  ext i j
  obtain ⟨a,rfl⟩ := (halves b).surjective j
  simp only [combine, Matrix.submatrix_apply, Matrix.add_apply, Equiv.symm_apply_apply]
  cases a <;> rfl

private theorem combine_smul (U V : Middle k b n) (c : ZMod n) :
    combine (c • U) (c • V) = c • combine U V := by
  ext i j
  obtain ⟨a,rfl⟩ := (halves b).surjective j
  simp only [combine, Matrix.submatrix_apply, Matrix.smul_apply, Equiv.symm_apply_apply]
  cases a <;> rfl

private theorem middle (Y Y' : Middle k (b+b) n) :
    Y * (J b n)ᵀ * Y'ᵀ = plus Y * (plus Y')ᵀ - minus Y * (minus Y')ᵀ := by
  have he (U V P Q : Middle k b n) :
      combine U V * (J b n)ᵀ * (combine P Q)ᵀ = U * Pᵀ - V * Qᵀ := by
    let e := (halves b).symm
    let M := fromBlocks (1 : ModSq b n) 0 0 (-1 : ModSq b n)
    change (fromCols U V).submatrix id e * Mᵀ.submatrix e e *
      (fromCols P Q)ᵀ.submatrix e id = _
    rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
    simp [M,fromBlocks_transpose,fromCols_mul_fromBlocks,transpose_fromCols,
      fromCols_mul_fromRows,sub_eq_add_neg]
  simpa only [combine_parts] using he (plus Y) (minus Y) (plus Y') (minus Y')

variable [NeZero n]

private theorem negFrame_gram (D : Layout k ℓ b) (n : ℕ) [NeZero n] :
    negFrame D n * (negFrame D n)ᵀ = -1 :=
  map_frame (modN n) _ (D.form.gram n)

private theorem pack_pair (D : Layout k ℓ b) (A B A' B' : ModSq k n)
    (Y Y' : Middle k (b+b) n) :
    pack D A B Y * (pack D A' B' Y')ᵀ =
      A*A'ᵀ - B*B'ᵀ + Y * (J b n)ᵀ * Y'ᵀ := by
  let F := fromCols (fromCols A (plus Y)) (fromCols B (minus Y) * negFrame D n)
  let F' := fromCols (fromCols A' (plus Y')) (fromCols B' (minus Y') * negFrame D n)
  change F.submatrix id D.col * F'ᵀ.submatrix D.col id = _
  rw [submatrix_mul_equiv,submatrix_id_id,middle]
  unfold F F'
  rw [transpose_fromCols,fromCols_mul_fromRows,transpose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (negFrame D n) (negFrame D n)ᵀ,negFrame_gram,
    Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg]
  simp only [transpose_fromCols,fromCols_mul_fromRows]
  abel

private theorem pack_add (D : Layout k ℓ b) (A B A' B' : ModSq k n)
    (Y Y' : Middle k (b+b) n) :
    pack D A B Y + pack D A' B' Y' = pack D (A+A') (B+B') (Y+Y') := by
  have h (U V : ModSq k n) (P Q : Middle k b n) :
      fromCols (U+V) (P+Q) = fromCols U P + fromCols V Q := by
    ext i (j|j) <;> rfl
  have hp : plus (Y+Y') = plus Y + plus Y' := rfl
  have hm : minus (Y+Y') = minus Y + minus Y' := rfl
  unfold pack
  rw [hp,hm,h,h,Matrix.add_mul]
  ext i j
  obtain ⟨a,rfl⟩ := D.col.symm.surjective j
  simp only [submatrix_apply, Matrix.add_apply, Equiv.apply_symm_apply]
  cases a <;> rfl

private theorem pack_noise (D : Layout k ℓ b) (w : Middle k ℓ n) :
    pack D ((front D w).submatrix id Sum.inl) ((back D w).submatrix id Sum.inl)
      (combine ((front D w).submatrix id Sum.inr) ((back D w).submatrix id Sum.inr)) = w := by
  have split (M : Matrix (Fin k) (Half k b) (ZMod n)) :
      fromCols (M.submatrix id Sum.inl) (M.submatrix id Sum.inr) = M := by
    ext i (j|j) <;> rfl
  have hv : negFrame D n * (-(negFrame D n)ᵀ) = 1 := by
    rw [Matrix.mul_neg,negFrame_gram,neg_neg]
  have hback : back D w * negFrame D n =
      w.submatrix id (fun j => D.col.symm (.inr j)) := by
    rw [back,← Matrix.mul_neg,Matrix.mul_assoc,mul_eq_one_comm.mp hv,Matrix.mul_one]
  rw [pack,plus_combine,minus_combine,split,split,hback]
  ext i j
  obtain ⟨a,rfl⟩ := D.col.symm.surjective j
  simp only [submatrix_apply, Equiv.apply_symm_apply]
  cases a <;> rfl

private theorem pack_value (D : Layout k ℓ b) (x : Base k b) :
    Mesh.reduce n (D.value n (project n x)) =
      pack D (1 + C (atN n x)) (1 - C (atN n x)) ((2 : ZMod n) • phi (atN n x)) := by
  have he : Mesh.reduce n (D.value n (project n x)) =
      ((chart (project n x) (D.form.H n)).map (modN n)).submatrix id D.col := rfl
  rw [he, ← chart_map]
  let g := atN n x
  have hp : left g + right g = fromCols (1+C g) ((2 : ZMod n) • (g.Z + g.W)) := by
    rw [smul_add]
    ext i (j|j) <;> rfl
  have hm : left g - right g = fromCols (1-C g) ((2 : ZMod n) • (g.Z - g.W)) := by
    rw [smul_sub]
    ext i (j|j) <;> rfl
  change (chart g (negFrame D n)).submatrix id D.col = _
  rw [chart,hp,hm,pack,phi,← combine_smul,plus_combine,minus_combine]

private theorem pack_with_noise (D : Layout k ℓ b) (x : Base k b) (w : Middle k ℓ n) :
    Mesh.reduce n (D.value n (project n x)) + w =
      pack D (A D x w) (S D w - A D x w) (P D x w) := by
  conv_lhs => rw [pack_value, ← pack_noise D w, pack_add]
  unfold A S P
  congr 1
  abel

omit [NeZero n] in
private theorem phi_mul (g h : Point k b (ZMod n)) :
    phi (g*h) = phi g + phi h := by
  simp only [phi,Point.mul_Z,Point.mul_W]
  rw [add_add_add_comm,add_sub_add_comm,combine_add]

theorem phi_move (i : Columns (b+b) k n) (hi : good i) :
    phi (atN n (move i)) = (Matrix.of i)ᵀ := by
  rw [move, dite_eq_left hi, (atN_onto n (preimage hi.choose)).choose_spec]
  let j := hi.choose
  let U := plus (Matrix.of j)ᵀ
  let V := minus (Matrix.of j)ᵀ
  change combine ((U+V)+(U-V)) ((U+V)-(U-V)) = _
  rw [show U+V+(U-V) = (2 : ZMod n) • U by rw [two_smul]; abel,
      show U+V-(U-V) = (2 : ZMod n) • V by rw [two_smul]; abel,combine_smul]
  unfold U V
  rw [combine_parts]
  ext r a
  exact (hi.choose_spec a r).symm

private theorem pack_offset (D : Layout k ℓ b) (i : Columns (b+b) k n) (hi : ¬ good i) :
    Mesh.reduce n (record n (offset D i)) = pack D 0 0 ((2 : ZMod n) • (Matrix.of i)ᵀ) := by
  ext r a
  simp [Mesh.reduce,record,offset,hi]

/-- In the transformed coordinates the leading sum S depends only on the
noise. The middle block acquires the prescribed increment at every index. -/
theorem output_pack (D : Layout k ℓ b) (x : Base k b) (w : Middle k ℓ n)
    (i : Columns (b+b) k n) :
    output D x w i = pack D (A D (x * move i) w) (S D w - A D (x * move i) w)
      ((2 : ZMod n) • (Matrix.of i)ᵀ + P D x w) := by
  rw [output, pack_with_noise]
  by_cases hi : good i
  · have hz : Mesh.reduce n (record n (offset D i)) = 0 := by
      ext r a
      simp [Mesh.reduce,record,offset_good D i hi]
    rw [hz,add_zero,P,P,map_mul,phi_mul,phi_move i hi,smul_add,add_comm _ ((2 : ZMod n) • _),
      add_assoc]
  · rw [pack_offset D i hi,pack_add,add_zero,add_zero,move,dite_eq_right hi,mul_one,add_comm (P D x w)]

/-- Rectangular form, valid for arbitrary independent noise matrices. -/
theorem gram (D : Layout k ℓ b) (x y : Base k b) (w u : Middle k ℓ n)
    (i j : Columns (b+b) k n) :
    output D x w i * (output D y u j)ᵀ =
      shifted (J b n) (P D x w) (P D y u) (L D x y w u) (R D x y w u) i j := by
  rw [output_pack,output_pack,pack_pair,shifted,L,R]
  simp only [transpose_sub,transpose_add,transpose_smul,transpose_transpose,Matrix.sub_mul,
    Matrix.mul_sub]
  abel

end FiniteBorsuk.MatrixModel.Split.Shift
