module

public import FiniteBorsuk.HurwitzPolarDecay

/-!
# Splitting off the first quaternion

The first block realizes pairing with the first frame vector. The
splitting preserves the precise volume normalization, since the
product with its Euclidean norm is isometric to the full space.
-/

@[expose] public noncomputable section
open MeasureTheory WithLp
open scoped Quaternion RealInnerProductSpace

namespace FiniteBorsuk.Hurwitz.Lattice

abbrev Tail := EuclideanSpace ℝ (Fin 4 × Fin 4)

def join (z : Arch) (w : Tail) : E :=
  toLp 2 fun k : Axis => Fin.cases (z k.2) (fun j => w (j,k.2)) k.1

namespace Frame

def rotate (g : symplectic) : E ≃ₗᵢ[ℝ] E := asIso g.val

theorem continuous_rotate : Continuous (fun p : symplectic × E => rotate p.1 p.2) :=
  (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    continuous_snd

theorem rotate_H (g : symplectic) (x y : E) : H (rotate g x) (rotate g y) = H x y :=
  g.prop x y

end Frame

@[simp] lemma join_zero_apply (z : Arch) (w : Tail) (k : Fin 4) : join z w (0,k) = z k := rfl

@[simp] lemma join_succ_apply (z : Arch) (w : Tail) (j k : Fin 4) :
    join z w (j.succ,k) = w (j,k) := rfl

lemma block_join_zero (z : Arch) (w : Tail) : block (join z w) 0 = Arc.e.symm z := by
  unfold block
  congr 1

theorem join_H (z : Arch) (w : Tail) :
    Frame.H (Frame.axis 0).val (join z w) = Arc.e.symm z := by
  have hb (j : Fin 5) : block (Frame.axis 0).val j = if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl]
      ext <;> norm_num [block,Frame.axis,EuclideanSpace.single,PiLp.single_apply,Arc.e]
    · rw [ite_eq_right hj]
      unfold block
      refine (map_eq_zero_iff _ Arc.e.symm.injective).mpr ?_
      ext k
      simp only [Frame.axis,EuclideanSpace.single,PiLp.single_apply,Prod.mk.injEq,
        hj,false_and,ite_false,PiLp.zero_apply]
  rw [Frame.H,Chart.form,Finset.sum_eq_single 0]
  · rw [hb,ite_eq_left rfl,star_one,one_mul,block_join_zero]
  · intro j _ hj
    rw [hb,ite_eq_right hj,star_zero,zero_mul]
  · simp

theorem join_norm (z : Arch) (w : Tail) :
    ‖join z w‖^2 = ‖z‖^2 + ‖w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq z,EuclideanSpace.norm_sq_eq w,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [join_zero_apply,join_succ_apply]

def joinLinear : WithLp 2 (Arch × Tail) →ₗ[ℝ] E where
  toFun p := join p.fst p.snd
  map_add' p q := by
    ext k
    obtain ⟨j,k⟩ := k
    cases j using Fin.cases <;> rfl
  map_smul' c p := by
    ext k
    obtain ⟨j,k⟩ := k
    cases j using Fin.cases <;> rfl

def joinIso : WithLp 2 (Arch × Tail) ≃ₗᵢ[ℝ] E := by
  let f : WithLp 2 (Arch × Tail) →ₗᵢ[ℝ] E :=
    ⟨joinLinear,fun p => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((join_norm p.fst p.snd).trans (WithLp.prod_norm_sq_eq_of_L2 p).symm)⟩
  apply LinearIsometryEquiv.ofSurjective f
  intro x
  let z : Arch := toLp 2 (fun k => x (0,k))
  let w : Tail := toLp 2 (fun k : Fin 4 × Fin 4 => x (k.1.succ,k.2))
  refine ⟨toLp 2 (z,w),?_⟩
  change join z w = x
  ext k
  obtain ⟨j,k⟩ := k
  cases j using Fin.cases <;> rfl

theorem continuous_join : Continuous (Function.uncurry join) :=
  joinIso.continuous.comp (WithLp.prod_continuous_toLp 2 Arch Tail)

theorem join_preserving :
    MeasurePreserving (Function.uncurry join)
      ((volume : Measure Arch).prod (volume : Measure Tail)) (volume : Measure E) :=
  joinIso.measurePreserving.comp (WithLp.volume_preserving_toLp Arch Tail)

end FiniteBorsuk.Hurwitz.Lattice
