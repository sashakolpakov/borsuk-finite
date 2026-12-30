import FiniteBorsuk.HeightLattice
import FiniteBorsuk.HeightArcCharacters
import FiniteBorsuk.HeightCoupling

/-!
Partition all permitted sites into child classes, including sites
which happen not to occur in the two integer lists. The principal
character sum is constant on the product of two such classes.
-/
noncomputable section
open PointCount SieveData Prefix Configuration
open scoped Classical
namespace FiniteBorsuk.Height
attribute [local instance] Sieve.vectorEq
local instance : NeZero J := ⟨Paper.J_pos.ne'⟩

variable {i L : ℕ} {t : Tags (J^i)} {u v : Tags J} {x y : Vector9}

theorem has_finer (hi : i < 16) (h : inClass i x t) : ∃ b, inClass (i+1) x b := by
  obtain ⟨a,_,ha⟩ := h
  have pos := pow_pos Paper.J_pos (i+1)
  obtain ⟨b,hb,h,_⟩ := prefix_once Paper.prefix_collision pos
    (Paper.scale_dvd_half (i := i+1) hi) (fun _ => 0)
    (x := x) ⟨a,ha⟩
  obtain ⟨c,_,e⟩ := List.mem_map.mp hb
  have hc : digits c = b := by simpa only [zero_add] using e
  rw [← hc] at h
  exact ⟨c,h⟩

def nextDigit (i : ℕ) (x : Vector9) := ((extend J i).symm (tagOf (i+1) x)).2

theorem digit_spec (hi : i < 16) (h : inClass i x t) :
    inClass (i+1) x (extend J i (t,nextDigit i x)) := by
  have h' : inClass (i+1) x (tagOf (i+1) x) := by
    rw [tagOf,dite_eq_left (has_finer hi h)]
    exact (has_finer hi h).choose_spec
  let p := (extend J i).symm (tagOf (i+1) x)
  have g : inClass (i+1) x (extend J i (p.1,p.2)) := by
    rw [Prod.mk.eta,show extend J i p = _ from (extend J i).apply_symm_apply _]
    exact h'
  have eq := prefix_unique hi.le (parent_prefix g) h
  exact eq ▸ g

theorem digit_eq (hi : i < 16) (h : inClass (i+1) x (extend J i (t,u))) :
    nextDigit i x = u :=
  (Prod.mk.inj ((extend J i).injective
    (prefix_unique (i := i+1) hi (digit_spec hi (parent_prefix h)) h))).2

theorem sites_fiber (hi : i < 16) (L : ℕ) (t : Tags (J^i)) (u : Tags J) :
    (sites L i t).filter (fun x => nextDigit i x = u) =
      sites L (i+1) (extend J i (t,u)) := by
  ext a
  rw [Finset.mem_filter,sites,sites,HeightArc.mem_permitted,HeightArc.mem_permitted]
  exact ⟨fun ⟨⟨ha,h⟩,e⟩ => ⟨ha,e ▸ digit_spec hi h⟩,
    fun ⟨ha,h⟩ => ⟨⟨ha,parent_prefix h⟩,digit_eq hi h⟩⟩

theorem sites_sum {A : Type*} [AddCommMonoid A] (hi : i < 16) (L : ℕ)
    (t : Tags (J^i)) (f : Vector9 → A) :
    (∑ a ∈ sites L i t, f a) =
      ∑ u : Tags J, ∑ a ∈ sites L (i+1) (extend J i (t,u)), f a := by
  simp_rw [← sites_fiber hi]
  exact (Finset.sum_fiberwise (sites L i t) (nextDigit i) f).symm

private theorem kernel_congr {a b c d : Param} (ha : Cong J a b) (hc : Cong J c d) :
    Paper.prefixKernel a c = Paper.prefixKernel b d := by
  have h : Cong J (Prefix.diff a c) (Prefix.diff b d) := by
    intro k
    unfold Prefix.diff plus
    convert Int.dvd_sub (ha k) (hc k) using 1
    ring
  unfold Paper.prefixKernel Paper.kernelSupport
  rw [propext (Paper.kernel_periodic _ _ h)]

private theorem digit_lift (h : inClass (i+1) x (extend J i (t,u))) :
    ∃ z, Cong J z (digits u) ∧
      Cong M x (Paper.prefixChart (plus (digits t) (J^i) z)) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,rfl⟩ := ha.repr
  refine ⟨plus (digits u) J b,fun k => ?_,?_⟩
  · unfold plus
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  have eq : plus (digits (extend J i (t,u))) (J^(i+1)) b =
      plus (digits t) (J^i) (plus (digits u) J b) := by
    funext k
    unfold plus digits
    rw [extend_val,Nat.cast_add,Nat.cast_mul,pow_succ]
    push_cast
    ring
  rw [← eq]
  exact hx

theorem digit_character (hi : i < 16)
    (hx : inClass (i+1) x (extend J i (t,u)))
    (hy : inClass (i+1) y (extend J i (t,v))) :
    (∑ r ∈ HeightArc.centers ((J^i)^2 * J), Sampling.wave (dot x y) (r.val : ℝ)) =
      ((J:ℂ)^i)^2 * (kernel u v : ℂ) := by
  obtain ⟨a,ha,hx⟩ := digit_lift hx
  obtain ⟨b,hb,hy⟩ := digit_lift hy
  rw [HeightArc.principal_sum hi _ _ _ hx hy,kernel_congr ha hb,kernel]
  push_cast
  rfl

end FiniteBorsuk.Height
