import FiniteBorsuk.HeightSiteDigits
import FiniteBorsuk.HeightSiteCount
import FiniteBorsuk.HeightArcOutside

/-! The joint distribution of the old class and the supplementary
nine coordinates is a product, even after fixing a child digit. -/
noncomputable section
open PointCount SieveData Prefix Configuration
open scoped Classical
namespace FiniteBorsuk.Height
open HeightArc
attribute [local instance] Sieve.vectorEq

variable {e i : ℕ} [NeZero e]

omit [NeZero e] in
theorem residue_eq (x y : Vector9) :
    residue (e := e) x = residue y ↔ Cong e x y := by
  simp only [funext_iff,residue,Cong]
  exact forall_congr' fun k => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _)

def splice (cop : e.Coprime M) (x : Vector9) (a : Extra e) : Vector9 :=
  wrap 0 (M*e) (noisy M x ((noisePerm cop x).symm a))

theorem splice_old (cop : e.Coprime M) (x : Vector9) (a : Extra e) :
    Cong M (splice cop x a) x :=
  ((wrap_cong _ _ _).symm.down (Int.natCast_dvd_natCast.mpr
    (dvd_mul_right M e))).trans (noisy_cong _ _ _)

theorem splice_new (cop : e.Coprime M) (x : Vector9) (a : Extra e) :
    residue (splice cop x a) = a := by
  refine Eq.trans ((residue_eq _ _).mpr
    ((wrap_cong 0 (M*e) _).symm.down (Int.natCast_dvd_natCast.mpr (dvd_mul_left e M)))) ?_
  exact (noisePerm cop x).apply_symm_apply a

theorem splice_mem (cop : e.Coprime M) {x : Vector9} {t : Tags (J^i)} (hx : x ∈ sites M i t)
    (a : Extra e) : splice cop x a ∈ sites (M*e) i t :=
  mem_permitted.mpr ⟨wrap_inside (Nat.mul_pos Paper.prefix_modulus_pos (NeZero.pos e)) _ _,
    (InPrefix.periodic (splice_old cop _ _)).mpr (mem_permitted.mp hx).2⟩

private theorem splice_card (hi : i ≤ 16) (t : Tags (J^i)) :
    (sites (M*e) i t).card = (sites M i t).card * e^9 := by
  have h := sites_size hi (by decide : 0 < 1) t
  rw [Nat.mul_one] at h
  have pos : 0 < 128*M^2*(J^i)^7 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos Paper.prefix_modulus_pos))
      (Nat.pow_pos (Nat.pow_pos Paper.J_pos))
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [sites_size hi (NeZero.pos e),← Nat.mul_assoc,h,Nat.mul_pow]

private theorem product_sum {X Y K : Type} [AddCommMonoid K] [Fintype Y]
    (S U : Finset X) (F : X → Y → X) (f : X → K)
    (hm : ∀ x ∈ S, ∀ a, F x a ∈ U)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ a b, F x a = F y b → x = y ∧ a = b)
    (hc : U.card = S.card * Fintype.card Y) :
    (∑ z ∈ U, f z) = ∑ x ∈ S, ∑ a, f (F x a) := by
  let V := S ×ˢ (Finset.univ : Finset Y)
  have inj : Set.InjOn (Function.uncurry F) V := by
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy eq
    obtain ⟨rfl,rfl⟩ := hi x (Finset.mem_product.mp hx).1 y (Finset.mem_product.mp hy).1 u v eq
    rfl
  have same : V.image (Function.uncurry F) = U := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨⟨x,u⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact hm x (Finset.mem_product.mp hp).1 u
    rw [Finset.card_image_of_injOn inj,Finset.card_product,Finset.card_univ,hc]
  rw [← same,Finset.sum_image inj,Finset.sum_product]
  rfl

theorem splice_sum {K : Type} [AddCommMonoid K] (cop : e.Coprime M) (hi : i ≤ 16)
    (t : Tags (J^i)) (f : Vector9 → K) :
    (∑ a ∈ sites (M*e) i t, f a) =
      ∑ x ∈ sites M i t, ∑ u : Extra e, f (splice cop x u) := by
  refine product_sum _ _ (splice cop) f (fun _ hx => splice_mem cop hx) ?_ ?_
  · intro x hx y hy u v eq
    have h := (splice_old cop x u).symm
    rw [eq] at h
    have ho := (mem_permitted.mp hx).1.eq (mem_permitted.mp hy).1
      (h.trans (splice_old cop y v))
    exact ⟨ho,(splice_new cop x u).symm.trans ((congrArg residue eq).trans (splice_new cop y v))⟩
  rw [splice_card hi]
  simp [Extra,ZMod.card]

end FiniteBorsuk.Height
